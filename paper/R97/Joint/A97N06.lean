import Full96

/-! A wide-radius price for the (0,12) region. Both axes are integrated
against the mass and first moment bounds. A binary partition certifies
disjointness before the single progression error is charged. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 26000000
open scoped Classical
namespace Article169.A97N06
open Finset Real Sift Charge55 GoldbachBelowTwo.Sieve
open A92N11 (rad)
open A94N09 (scale scale_ge)
open A95N06.Edge (Side ok pts box inside axis value)
open private Article169.A94N06.Rect.quick Article169.A94N06.Rect.quick_eq from A94N06
open private Article169.A94N06.Rect.packed Article169.A94N06.Rect.packed_eq from A94N06
open private Article169.A96N06.Triangle.cross_eq from A96N06
variable {N p : ℕ}
open V04 (size)
open Duo55
open private Article169.A95N06.Edge.ker from A95N06
open private Article169.R66A14.X Article169.R66A14.x0 Article169.R66A14.level
  Article169.R66A14.ps Article169.R66A14.ap from R66A14
open private Article169.R66A17.bounds from R66A17
open private Article169.BQ16.keys Article169.BQ16.inject Article169.BQ16.acts
  Article169.BQ16.apart from Route60.Q16
open private Article169.BP08.eps_le from Route59.P08
open private Article169.R70A12.pre_bound from R70A12
open private Article169.B90N11.transport from B90N11
open private Article169.BQ11.product_eq from Route60.Q11
local notation "X" => Article169.R66A14.X
variable {q : ℕ} {t : Finset ℕ}
theorem wide_level {v : ℝ} (hn : threshold ≤ N)
    (hm : (N:ℝ)^v = modulus t) (hv : v ≤ 0.4) :
    Kernel53.level N ordinary (rad N t) = rad N t ∧
    log (Kernel53.level N ordinary (rad N t)) / log (Core53.z N ordinary) =
      (0.499899 - v)*11.49 + A94N09.step := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hd : ordinary ≤ 0.499899999999 - v := by unfold ordinary; linarith only [hv]
  rw [Kernel53.level,rad,R70A12.wide,← hm,← rpow_sub h0,Core53.z,
    max_eq_right (rpow_le_rpow_of_exponent_le hN.le hd),log_rpow h0,log_rpow h0]
  refine ⟨rfl,?_⟩
  rw [div_eq_iff (mul_pos (by norm_num [ordinary]) (log_pos hN)).ne',ordinary,A94N09.step]
  ring

open private Article169.R66A14.edge from R66A14

/-- No subrectangle of (0,13) can have a positive lower Buchstab kernel
at this radius. This statement concerns the kernel only. -/
theorem band13 (hn : threshold ≤ N) (hp : p ∈ J12a.band N 0)
    (hq : q ∈ J12a.band N 13) :
    let s := log (Kernel53.level N ordinary (rad N {p,q})) / log (Core53.z N ordinary)
    s ≤ 1.97188849998851 ∧ buchstabf cBuchstab s ≤ 0 := by
  have hne := Article169.BQ16.apart (by decide : 0 ≠ 13) hp hq
  have hN : (0:ℝ) < N := by exact_mod_cast zero_lt_one.trans (above hn)
  have hm : (N:ℝ)^(size N p + size N q) = modulus {p,q} := by
    rw [rpow_add hN,Article169.R66A14.ps hn hp,Article169.R66A14.ps hn hq,
      modulus,prod_pair hne,Nat.cast_mul]
  have hp' := BM19.band_size hp
  have hq' : (Article169.R66A14.edge 13:ℝ) ≤ size N q :=
    (V18.le_level_iff (by decide : 1 ≤ 13) (by decide)).mp (mem_filter.mp hq).2.ge
  have hq'' : size N q < (Article169.R66A14.edge 14:ℝ) := by
    apply lt_of_not_ge
    intro h
    have hl := (V18.le_level_iff (by decide : 1 ≤ 14) (by decide)).mpr h
    have hj : Tables.level N q = 13 := (mem_filter.mp hq).2
    omega
  norm_num [Article169.R66A14.edge,Tables.edges,List.getD,ordinary] at hp' hq' hq''
  have hv : size N p + size N q ≤ 0.4 := by linarith only [hp'.2,hq'']
  dsimp only
  rw [(wide_level hn hm hv).2]
  unfold A94N09.step
  constructor
  · linarith only [hp'.1,hq']
  · have hz : buchstabf cBuchstab 2 = 0 := by
      rw [buchstabf_eq_on_2_4 _ (le_refl _) (by norm_num)]
      norm_num
    refine (buchstabf_monotoneOn cBuchstab_pos (Set.mem_Ioi.mpr ?_)
      (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < 2)) ?_).trans_eq hz
    · linarith only [hv]
    · linarith only [hp'.1,hq']

#print axioms band13

def bill (N : ℕ) (t : Finset ℕ) :=
  Article169.BQ16.acts N t + BG08.loss N (rad N) t

def cost (N : ℕ) (z : ℕ × ℕ) := bill N {z.1,z.2}

private theorem cost_nn (N : ℕ) (z : ℕ × ℕ) : 0 ≤ cost N z := by
  unfold cost bill Article169.BQ16.acts
  rw [← Prime55.count_eq]
  exact add_nonneg (Nat.cast_nonneg _) (abs_nonneg _)

private def shift : ℚ := 0.000000999999

private theorem shift_real : (shift : ℝ) = 0.000000999999 := by norm_num [shift]

theorem pair (hn : threshold ≤ N) (he : Even N)
    (hp : p ∈ J12a.band N 0) (hq : q ∈ J12a.band N 12) (h : size N p + size N q ≤ 0.325834999999) :
    X N * (Article169.A95N06.Edge.ker (size N q - shift) (size N p) * Z13.a q * Z13.a p) ≤ bill N {p,q} := by
  have hne := Article169.BQ16.apart (by decide : 0 ≠ 12) hp hq
  have hN : (0:ℝ) < N := by exact_mod_cast zero_lt_one.trans (above hn)
  have hm : (N:ℝ)^(size N p + size N q) = modulus {p,q} := by
    rw [rpow_add hN,Article169.R66A14.ps hn hp,Article169.R66A14.ps hn hq,modulus,prod_pair hne,Nat.cast_mul]
  have hd := (wide_level hn hm (h.trans (by norm_num))).2
  have hv : 1 / ((modulus {p,q}).totient:ℝ) = Z13.a p * Z13.a q := by
    have ht' : ∀ r ∈ ({p,q} : Finset ℕ), r.Prime := by
      simp [(Prime55.facts hn (mem_filter.mp hp).1).1,(Prime55.facts hn (mem_filter.mp hq).1).1]
    rw [← Z13.rho_eq ht',Y05.rho,prod_pair hne]
  have hf : Article169.A95N06.Edge.ker (size N q - shift) (size N p) ≤ Kernel53.factor false N ordinary (rad N {p,q}) := by
    simp only [Article169.A95N06.Edge.ker,Kernel53.factor,Bool.false_eq_true,ite_false,hd]
    rw [shift_real,show (0.499899 - (size N q - 0.000000999999 + size N p))*11.49 =
      (0.499899 - (size N p + size N q))*11.49 + A94N09.step by unfold A94N09.step; ring]
    exact sub_le_sub le_rfl Article169.BP08.eps_le
  have hw := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf (Article169.R66A14.x0 he))
    (mul_nonneg (Article169.R66A14.ap hp) (Article169.R66A14.ap hq))
  have hprice : X N * (Article169.A95N06.Edge.ker (size N q - shift) (size N p) * Z13.a q * Z13.a p) ≤
      Ideal53.price false N (modulus {p,q}) ordinary (rad N {p,q}) (T09.X N) := by
    refine le_trans (le_of_eq (by ring)) (hw.trans_eq ?_)
    rw [← hv]
    unfold Article169.R66A14.X Ideal53.price
    ring
  refine hprice.trans (sub_le_iff_le_add.mp (le_trans ?_
    (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) (modulus {p,q}) (rad N {p,q})).1))
  rw [BG08.loss,sub_le_comm,abs_sub_comm]
  exact le_abs_self _

def fits (r s : Side) : Prop :=
  100/1149 ≤ r.a ∧ r.b ≤ 0.105 ∧ 0.22975 ≤ s.a ∧ s.b ≤ 0.24125 ∧ r.b + s.b ≤ 0.325834999999
instance (r s : Side) : Decidable (fits r s) := by unfold fits; infer_instance

theorem subset (hn : threshold ≤ N) {r s : Side} (h : fits r s) :
    box N r s ⊆ J12a.band N 0 ×ˢ J12a.band N 12 := by
  obtain ⟨ha,hb,hc,hd,_⟩ := h
  apply product_subset_product (inside hn (by decide : 0 < 16) _ _) (inside hn (by decide : 12 < 16) _ _)
  · have hx := (Rat.cast_le (K:=ℝ)).mpr ha
    norm_num [Range52.edge,Tables.edges,List.getD] at hx ⊢
    exact hx
  · have hx := (Rat.cast_le (K:=ℝ)).mpr hb
    norm_num [Range52.edge,Tables.edges,List.getD] at hx ⊢
    exact hx
  · have hx := (Rat.cast_le (K:=ℝ)).mpr hc
    norm_num [Range52.edge,Tables.edges,List.getD] at hx ⊢
    exact hx
  · have hx := (Rat.cast_le (K:=ℝ)).mpr hd
    norm_num [Range52.edge,Tables.edges,List.getD] at hx ⊢
    exact hx

/-- Translate just the kernel argument. The sides and the prime weights
are on the original coordinates. -/
private def ordinate (s : Side) (x : ℚ) :=
  s.u * Article169.A94N06.Rect.quick (x-shift) s.a +
  s.v * Article169.A94N06.Rect.quick (x-shift) s.b

private theorem ordinate_eq (s : Side) (x : ℚ) : ordinate s x = value s (x-shift) := by
  unfold ordinate A95N06.Edge.value
  simp only [Article169.A94N06.Rect.quick_eq]

private def integral (r s : Side) := r.u * ordinate s r.a + r.v * ordinate s r.b

theorem tile (hn : threshold ≤ N) (he : Even N) {r s : Side}
    (hr : ok r) (hs : ok s) (h : fits r s) :
    X N * (integral r s:ℝ) ≤ ∑ z ∈ box N r s, cost N z := by
  have hh : (r.b:ℝ) + s.b ≤ 0.325834999999 := by simpa using (Rat.cast_le (K:=ℝ)).mpr h.2.2.2.2
  have ha : 0.08 ≤ (r.a:ℝ) := by simpa using (Rat.cast_le (K:=ℝ)).mpr hr.1
  have hb := (Rat.cast_lt (K:=ℝ)).mpr hr.2.1
  have sub := subset hn h
  have h0 : 100/1149 ≤ (r.a:ℝ) := by simpa using (Rat.cast_le (K:=ℝ)).mpr h.1
  have hu0 : 0.08 ≤ ((r.a-shift:ℚ):ℝ) := by
    rw [Rat.cast_sub,shift_real]; linarith only [h0]
  have hv0 : 0.08 ≤ ((r.b-shift:ℚ):ℝ) := by
    rw [Rat.cast_sub,shift_real]; linarith only [h0,hb]
  have lu := A95N06.Edge.lower hn hs hu0 (by
    rw [Rat.cast_sub,shift_real]; linarith only [hh,hb])
  have lv := A95N06.Edge.lower hn hs hv0 (by
    rw [Rat.cast_sub,shift_real]; linarith only [hh])
  have hu := mul_le_mul_of_nonneg_left lu (Rat.cast_nonneg.mpr hr.2.2.2.1)
  have hv := mul_le_mul_of_nonneg_left lv (Rat.cast_nonneg.mpr hr.2.2.2.2.1)
  unfold integral A95N06.Edge.box
  rw [ordinate_eq,ordinate_eq]
  push_cast
  rw [sum_product,sum_comm]
  refine (mul_le_mul_of_nonneg_left (add_le_add hu hv) (Article169.R66A14.x0 he)).trans ?_
  rw [mul_sum,mul_sum,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun q hq => ?_
  have hq' := (Article169.R66A17.bounds hn (a:=(s.a:ℝ)) (b:=(s.b:ℝ)) (mem_filter.mp hq).1).2.2
  have hq0 : 0 ≤ Z13.a q := one_div_nonneg.mpr (sub_nonneg.mpr
    (by exact_mod_cast (Article169.R66A17.bounds hn (a:=(s.a:ℝ)) (b:=(s.b:ℝ)) (mem_filter.mp hq).1).1.one_le))
  have ax := mul_le_mul_of_nonneg_right
    (axis hn hr (x:=size N q - shift) (by rw [shift_real]; linarith only [hh,hq'])) hq0
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left ax (Article169.R66A14.x0 he)).trans ?_)
  · unfold Article169.A95N06.Edge.ker
    rw [Rat.cast_sub,Rat.cast_sub,
      show (r.a:ℝ) - shift + size N q = size N q - shift + r.a by ring,
      show (r.b:ℝ) - shift + size N q = size N q - shift + r.b by ring]
    ring
  rw [sum_mul,mul_sum]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hp0,hq0'⟩ := mem_product.mp (sub (show (p,q) ∈ box N r s from mem_product.mpr ⟨hp,hq⟩))
  have hp' := (Article169.R66A17.bounds hn (a:=(r.a:ℝ)) (b:=(r.b:ℝ)) (mem_filter.mp hp).1).2.2
  refine le_trans (le_of_eq ?_) (pair hn he hp0 hq0' (by linarith only [hh,hp',hq']))
  ring

def Admissible (N : ℕ) (t : Finset ℕ) : Prop :=
  t.card = 2 ∧ (∃ l, t ∈ Scheme53.eligible N l) ∧
    ∃ v : ℝ, (N:ℝ)^v = modulus t ∧ v ≤ 0.325834999999

theorem support (hn : threshold ≤ N) (ht : Admissible N t) :
    (modulus t:ℝ) * T04.width N ordinary (rad N t) ≤ (N:ℝ)^(0.4999:ℝ) ∧
    (modulus t:ℝ) ≤ (N:ℝ)^(0.4999:ℝ) := by
  obtain ⟨_,_,v,hm,hv⟩ := ht
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp : 0 < (modulus t:ℝ) := hm ▸ rpow_pos_of_pos (zero_lt_one.trans hN) v
  refine ⟨?_,hm.ge.trans (rpow_le_rpow_of_exponent_le hN.le (by linarith only [hv]))⟩
  change (modulus t:ℝ) * (T17.pre N ordinary * Kernel53.level N ordinary (rad N t)) ≤ _

  rw [(wide_level hn hm (hv.trans (by norm_num))).1,rad,R70A12.wide,mul_left_comm,mul_div_cancel₀ _ hp.ne']
  refine (mul_le_mul_of_nonneg_right (Article169.R70A12.pre_bound hn) (by positivity)).trans_eq ?_
  rw [← rpow_add (zero_lt_one.trans hN)]
  norm_num

theorem transfer {S : Finset (Finset ℕ)}
    (hn : threshold ≤ N) (he : Even N) (hs : ∀ t ∈ S, Admissible N t) :
    (∑ t ∈ S, BG08.loss N (rad N) t) ≤ 4.902e-12 * H N := by
  obtain ⟨a,ha⟩ := A88N12.full_account hn he
  have hb (t : Finset ℕ) (_ : t ∈ S) :
      |T04.beta false N ordinary (rad N t)| ≤ 0.00000000000001 := by
    have hv := (T10.density_le hn he (le_refl ordinary)).trans
      (one_div_le_one_div_of_le (by positivity : (0:ℝ) < 10^16)
        (pow_le_pow_right₀ (by norm_num) (by decide : 16 ≤ 10001)))
    exact (Ux06.beta_density hn (by norm_num [ordinary] : 0 < ordinary) _ _).trans
      ((mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2.9)).trans (by norm_num))
  have hh := Article169.B90N11.transport (s := S) (D := rad N)
    a hn he (fun t ht => (support hn (hs t ht)).1)
    (fun t ht => by rw [(hs t ht).1]; decide)
    (fun t ht => (hs t ht).2.1)
    (fun t ht => (support hn (hs t ht)).2)
    (fun _ => false) hb
  have hm : A85N12.hard a ≤ Bias79.error N (modulus a.B) a.Y := by
    unfold A85N12.hard Bias79.hard Bias79.error
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _
  refine hh.trans ?_
  linarith only [ha,hm,P13.hpos (above hn)]

theorem paid (hn : threshold ≤ N) (he : Even N) {S : Finset (ℕ × ℕ)}
    (hs : S ⊆ J12a.band N 0 ×ˢ J12a.band N 12)
    (hc : ∀ z ∈ S, size N z.1 + size N z.2 ≤ 0.325834999999) :
    ∑ z ∈ S, cost N z ≤ BQ16.cross N 0 12 + 4.902e-12 * H N := by
  let f := fun z : ℕ × ℕ ↦ ({z.1,z.2} : Finset ℕ)
  have hi : Set.InjOn f ↑S := (Article169.BQ16.inject (by decide : 0 ≠ 12) N).mono hs
  have hsub : S.image f ⊆ Article169.BQ16.keys N 0 12 := image_mono f hs
  have ha : ∀ t ∈ S.image f, Admissible N t := by
    intro t ht
    have hb : t ∈ Anchor57.bag N 12 := by
      rw [Anchor57.bag,Article169.BQ11.product_eq N (by decide : 1 ≤ 12)]
      exact hsub ht
    have hfit := BM06.eligible hn (by decide : 12 < 16) hb
    obtain ⟨⟨p,q⟩,hz,rfl⟩ := mem_image.mp ht
    obtain ⟨hp,hq⟩ := mem_product.mp (hs hz)
    have hpq := Article169.BQ16.apart (by decide : 0 ≠ 12) hp hq
    have hN : (0:ℝ) < N := by exact_mod_cast zero_lt_one.trans (above hn)
    refine ⟨card_eq_two.mpr ⟨p,q,hpq,rfl⟩,⟨_,hfit⟩,size N p + size N q,?_,hc _ hz⟩
    change (N:ℝ) ^ _ = (modulus {p,q}:ℝ)
    rw [rpow_add hN,Article169.R66A14.ps hn hp,Article169.R66A14.ps hn hq,
      modulus,prod_pair hpq,Nat.cast_mul]
  have hact : ∑ t ∈ S.image f, Article169.BQ16.acts N t ≤ BQ16.cross N 0 12 := by
    rw [Article169.A96N06.Triangle.cross_eq hn (by decide : 0 ≠ 12)]
    refine sum_le_sum_of_subset_of_nonneg hsub ?_
    intro t _ _
    unfold Article169.BQ16.acts
    rw [← Prime55.count_eq]
    exact Nat.cast_nonneg _
  have h := add_le_add hact (transfer hn he ha)
  rw [← sum_add_distrib,sum_image hi] at h
  exact h

private def pool (N : ℕ) :=
  (J12a.band N 0 ×ˢ J12a.band N 12).filter fun z ↦ size N z.1 + size N z.2 ≤ 0.325834999999

private theorem inside_pool (hn : threshold ≤ N) {r s : Side} (hf : fits r s)
    {p q : ℕ} (hp : p ∈ pts N r) (hq : q ∈ pts N s) :
    (p,q) ∈ pool N ∧ (r.a:ℝ) ≤ size N p ∧ size N p < r.b ∧
      (s.a:ℝ) ≤ size N q ∧ size N q < s.b := by
  have h₁ := (Article169.R66A17.bounds hn (a:=(r.a:ℝ)) (b:=(r.b:ℝ)) (mem_filter.mp hp).1).2
  have h₂ := (Article169.R66A17.bounds hn (a:=(s.a:ℝ)) (b:=(s.b:ℝ)) (mem_filter.mp hq).1).2
  have h₃ : (r.b:ℝ) + s.b ≤ 0.325834999999 := by
    simpa using (Rat.cast_le (K:=ℝ)).mpr hf.2.2.2.2
  exact ⟨mem_filter.mpr ⟨subset hn hf (mem_product.mpr ⟨hp,hq⟩),
    (add_le_add h₁.2.le h₂.2.le).trans h₃⟩,h₁.1,h₁.2,h₂⟩

private def passSide (s : Side) : Prop :=
  let w := s.b/s.a+1
  0.08 ≤ s.a ∧ s.a < s.b ∧ s.b ≤ 1 ∧ 0 ≤ s.u ∧ 0 ≤ s.v ∧
  s.u + s.v + 2/10^12 ≤ Article169.A94N06.Rect.packed ((w-2)/w) ∧
  s.b-s.a+1/10^12 ≤ s.a*s.u + s.b*s.v

private instance (s : Side) : Decidable (passSide s) := by
  unfold passSide
  dsimp only
  infer_instance

private theorem passed {s : Side} (h : passSide s) : ok s := by
  simpa only [passSide,Article169.A94N06.Rect.packed_eq,ok] using h

/-- Half-open cuts allow a local disjointness check at each branch. -/
private inductive Grid where
  | leaf : Side → Side → Grid
  | cutX : ℚ → Grid → Grid → Grid
  | cutY : ℚ → Grid → Grid → Grid

private def Grid.valid : Grid → ℚ → ℚ → ℚ → ℚ → Bool
  | .leaf r s, a,b,c,d =>
    decide (passSide r ∧ passSide s ∧ fits r s ∧ a ≤ r.a ∧ r.b ≤ b ∧ c ≤ s.a ∧ s.b ≤ d)
  | .cutX z l r, a,b,c,d =>
    decide (a ≤ z ∧ z ≤ b) && l.valid a z c d && r.valid z b c d
  | .cutY z l r, a,b,c,d =>
    decide (c ≤ z ∧ z ≤ d) && l.valid a b c z && r.valid a b z d

private def Grid.mass : Grid → ℚ
  | .leaf r s => integral r s
  | .cutX _ l r => l.mass + r.mass
  | .cutY _ l r => l.mass + r.mass

private theorem integrate (hn : threshold ≤ N) (he : Even N) (g : Grid)
    {a b c d : ℚ} (hv : g.valid a b c d = true) (S : Finset (ℕ × ℕ))
    (hc : ∀ z ∈ pool N, (a:ℝ) ≤ size N z.1 → size N z.1 < b →
      (c:ℝ) ≤ size N z.2 → size N z.2 < d → z ∈ S) :
    X N * (g.mass:ℝ) ≤ ∑ z ∈ S, cost N z := by
  induction g generalizing a b c d S with
  | leaf r s =>
    simp only [Grid.valid,decide_eq_true_eq] at hv
    obtain ⟨hr,hs,hf,ha,hb,hd,he'⟩ := hv
    refine (tile hn he (passed hr) (passed hs) hf).trans (sum_le_sum_of_subset_of_nonneg ?_
      (fun z _ _ ↦ cost_nn N z))
    rintro ⟨p,q⟩ h
    obtain ⟨hp,hq⟩ := mem_product.mp h
    obtain ⟨hz,h₁,h₂,h₃,h₄⟩ := inside_pool hn hf hp hq
    exact hc _ hz ((Rat.cast_le.mpr ha).trans h₁) (h₂.trans_le (Rat.cast_le.mpr hb))
      ((Rat.cast_le.mpr hd).trans h₃) (h₄.trans_le (Rat.cast_le.mpr he'))
  | cutX m l r ih ir =>
    simp only [Grid.valid,Bool.and_eq_true,decide_eq_true_eq] at hv
    obtain ⟨⟨⟨ha,hb⟩,hl⟩,hr⟩ := hv
    let f := fun z : ℕ × ℕ ↦ size N z.1 < (m:ℝ)
    rw [Grid.mass,Rat.cast_add,mul_add,← sum_filter_add_sum_filter_not S f]
    apply add_le_add (ih hl _ ?_) (ir hr _ ?_)
    · intro z hz h₁ h₂ h₃ h₄
      exact mem_filter.mpr ⟨hc z hz h₁ (h₂.trans_le (Rat.cast_le.mpr hb)) h₃ h₄,h₂⟩
    · intro z hz h₁ h₂ h₃ h₄
      exact mem_filter.mpr ⟨hc z hz ((Rat.cast_le.mpr ha).trans h₁) h₂ h₃ h₄,not_lt.mpr h₁⟩
  | cutY m l r ih ir =>
    simp only [Grid.valid,Bool.and_eq_true,decide_eq_true_eq] at hv
    obtain ⟨⟨⟨ha,hb⟩,hl⟩,hr⟩ := hv
    let f := fun z : ℕ × ℕ ↦ size N z.2 < (m:ℝ)
    rw [Grid.mass,Rat.cast_add,mul_add,← sum_filter_add_sum_filter_not S f]
    apply add_le_add (ih hl _ ?_) (ir hr _ ?_)
    · intro z hz h₁ h₂ h₃ h₄
      exact mem_filter.mpr ⟨hc z hz h₁ h₂ h₃ (h₄.trans_le (Rat.cast_le.mpr hb)),h₄⟩
    · intro z hz h₁ h₂ h₃ h₄
      exact mem_filter.mpr ⟨hc z hz h₁ h₂ ((Rat.cast_le.mpr ha).trans h₃) h₄,not_lt.mpr h₃⟩

private theorem grid_lower (hn : threshold ≤ N) (he : Even N) (g : Grid)
    (hv : g.valid 0 1 0 1 = true) {u : ℚ} (hu : u ≤ g.mass) :
    (u:ℝ) * BE11.base N ≤ BQ16.cross N 0 12 + 4.902e-12 * H N := by
  rw [mul_comm]
  have hi := integrate hn he g hv (pool N) (fun _ hz _ _ _ _ ↦ hz)
  refine (mul_le_mul_of_nonneg_left (Rat.cast_le.mpr hu) (Article169.R66A14.x0 he)).trans
    (hi.trans (paid hn he (filter_subset _ _) ?_))
  exact fun z hz ↦ (mem_filter.mp hz).2

namespace Mesh
/- 68 coarse intervals per axis. At the diagonal each remaining
triangle is bisected three times. Only the 2754 inscribed boxes enter
the integral. The endpoints and moment weights are checked below. -/
private def s0 : Side := ⟨0.087032201915,0.0871653312985,0.00076442972466,0.00076405815674⟩
private def s1 : Side := ⟨0.22975,0.2298831293835,0.00028965962079,0.000289625806⟩
private def s2 : Side := ⟨0.2298831293835,0.230016258767,0.00028949189461,0.00028945815484⟩
private def s3 : Side := ⟨0.230016258767,0.2301493881505,0.00028932436465,0.00028929069557⟩
private def s4 : Side := ⟨0.2301493881505,0.230282517534,0.00028915701899,0.00028912343943⟩
private def s5 : Side := ⟨0.230282517534,0.2304156469175,0.00028898987762,0.00028895636577⟩
private def s6 : Side := ⟨0.2304156469175,0.230548776301,0.00028882294057,0.00028878947389⟩
private def s7 : Side := ⟨0.230548776301,0.2306819056845,0.00028865618785,0.0002886227831⟩
private def s8 : Side := ⟨0.2306819056845,0.230815035068,0.00028848961412,0.00028845629807⟩
private def s9 : Side := ⟨0.230815035068,0.2309481644515,0.00028832324601,0.00028828999152⟩
private def s10 : Side := ⟨0.2309481644515,0.231081293835,0.00028815707286,0.00028812387344⟩
private def s11 : Side := ⟨0.231081293835,0.2312144232185,0.00028799108134,0.00028795795649⟩
private def s12 : Side := ⟨0.2312144232185,0.231347552602,0.0002878252728,0.00028779223866⟩
private def s13 : Side := ⟨0.231347552602,0.2314806819855,0.00028765968073,0.00028762668582⟩
private def s14 : Side := ⟨0.2314806819855,0.231613811369,0.00028749426647,0.00028746133595⟩
private def s15 : Side := ⟨0.231613811369,0.2317469407525,0.00028732902345,0.00028729619496⟩
private def s16 : Side := ⟨0.2317469407525,0.231880070136,0.00028716399473,0.00028713121916⟩
private def s17 : Side := ⟨0.231880070136,0.2320131995195,0.00028699915112,0.00028696643707⟩
private def s18 : Side := ⟨0.2320131995195,0.232146328903,0.00028683449562,0.00028680184504⟩
private def s19 : Side := ⟨0.232146328903,0.2322794582865,0.00028667002867,0.00028663744198⟩
private def s20 : Side := ⟨0.2322794582865,0.23241258767,0.00028650574807,0.00028647322944⟩
private def s21 : Side := ⟨0.23241258767,0.2325457170535,0.00028634164902,0.00028630921157⟩
private def s22 : Side := ⟨0.2325457170535,0.232678846437,0.00028617774163,0.00028614537762⟩
private def s23 : Side := ⟨0.232678846437,0.2328119758205,0.00028601403343,0.00028598171942⟩
private def s24 : Side := ⟨0.2328119758205,0.232945105204,0.00028585049438,0.00028581826635⟩
private def s25 : Side := ⟨0.232945105204,0.2330782345875,0.00028568716185,0.00028565498042⟩
private def s26 : Side := ⟨0.2330782345875,0.233211363971,0.00028552400067,0.00028549189614⟩
private def s27 : Side := ⟨0.233211363971,0.2333444933545,0.00028536104311,0.00028532898062⟩
private def s28 : Side := ⟨0.2333444933545,0.233477622738,0.00028519824883,0.00028516627354⟩
private def s29 : Side := ⟨0.233477622738,0.2336107521215,0.00028503564504,0.00028500374707⟩
private def s30 : Side := ⟨0.2336107521215,0.233743881505,0.0002848732389,0.00028484139342⟩
private def s31 : Side := ⟨0.233743881505,0.2338770108885,0.00028471101749,0.00028467922487⟩
private def s32 : Side := ⟨0.2338770108885,0.234010140272,0.00028454896535,0.00028451725624⟩
private def s33 : Side := ⟨0.234010140272,0.2341432696555,0.00028438711718,0.00028435545222⟩
private def s34 : Side := ⟨0.2341432696555,0.234276399039,0.00028422543488,0.00028419385026⟩
private def s35 : Side := ⟨0.234276399039,0.2344095284225,0.00028406394818,0.00028403242002⟩
private def s36 : Side := ⟨0.2344095284225,0.234542657806,0.00028390263151,0.00028387118643⟩
private def s37 : Side := ⟨0.234542657806,0.2346757871895,0.00028374150962,0.00028371012413⟩
private def s38 : Side := ⟨0.2346757871895,0.234808916573,0.00028358056954,0.00028354924546⟩
private def s39 : Side := ⟨0.234808916573,0.2349420459565,0.00028341981345,0.00028338854762⟩
private def s40 : Side := ⟨0.2349420459565,0.23507517534,0.00028325924102,0.00028322803032⟩
private def s41 : Side := ⟨0.23507517534,0.2352083047235,0.00028309883181,0.00028306771337⟩
private def s42 : Side := ⟨0.2352083047235,0.235341434107,0.00028293863353,0.00028290754847⟩
private def s43 : Side := ⟨0.235341434107,0.2354745634905,0.00028277858543,0.00028274759572⟩
private def s44 : Side := ⟨0.2354745634905,0.235607692874,0.00028261874803,0.00028258779402⟩
private def s45 : Side := ⟨0.235607692874,0.2357408222575,0.00028245907331,0.00028242819075⟩
private def s46 : Side := ⟨0.2357408222575,0.235873951641,0.00028229958152,0.00028226876506⟩
private def s47 : Side := ⟨0.235873951641,0.2360070810245,0.00028214027281,0.00028210951619⟩
private def s48 : Side := ⟨0.2360070810245,0.236140210408,0.00028198114488,0.00028195044583⟩
private def s49 : Side := ⟨0.236140210408,0.2362733397915,0.00028182219301,0.00028179155809⟩
private def s50 : Side := ⟨0.2362733397915,0.236406469175,0.00028166341,0.00028163285956⟩
private def s51 : Side := ⟨0.236406469175,0.2365395985585,0.00028150482179,0.00028147432371⟩
private def s52 : Side := ⟨0.2365395985585,0.236672727942,0.00028134639859,0.00028131597971⟩
private def s53 : Side := ⟨0.236672727942,0.2368058573255,0.00028118816151,0.00028115780586⟩
private def s54 : Side := ⟨0.2368058573255,0.236938986709,0.00028103011152,0.00028099980059⟩
private def s55 : Side := ⟨0.236938986709,0.2370721160925,0.00028087222934,0.00028084198257⟩
private def s56 : Side := ⟨0.2370721160925,0.237205245476,0.00028071452892,0.00028068433726⟩
private def s57 : Side := ⟨0.237205245476,0.2373383748595,0.00028055698618,0.00028052688813⟩
private def s58 : Side := ⟨0.2373383748595,0.237471504243,0.00028039964596,0.00028036958977⟩
private def s59 : Side := ⟨0.237471504243,0.2376046336265,0.00028024246157,0.00028021248825⟩
private def s60 : Side := ⟨0.2376046336265,0.23773776301,0.00028008547313,0.00028005554288⟩
private def s61 : Side := ⟨0.23773776301,0.2378708923935,0.00027992864703,0.00027989878666⟩
private def s62 : Side := ⟨0.2378708923935,0.238004021777,0.00027977200082,0.00027974220146⟩
private def s63 : Side := ⟨0.238004021777,0.2381371511605,0.00027961553186,0.00027958578933⟩
private def s64 : Side := ⟨0.2381371511605,0.238270280544,0.00027945923516,0.00027942955467⟩
private def s65 : Side := ⟨0.238270280544,0.2384034099275,0.00027930310335,0.00027927350426⟩
private def s66 : Side := ⟨0.2384034099275,0.238536539311,0.00027914716255,0.00027911761141⟩
private def s67 : Side := ⟨0.238536539311,0.2386696686945,0.0002789913828,0.00027896190548⟩
private def s68 : Side := ⟨0.087032201915,0.08709876660675,0.00038229889327,0.0003822370808⟩
private def s69 : Side := ⟨0.2386696686945,0.23873623338625,0.00013941405677,0.00013944588782⟩
private def s70 : Side := ⟨0.087032201915,0.087065484260875,0.00019114708811,0.00019119396232⟩
private def s71 : Side := ⟨0.23873623338625,0.238769515732125,0.00006965721848,0.00006974359715⟩
private def s72 : Side := ⟨0.087032201915,0.0870488430879375,0.00009552619726,0.00009566260003⟩
private def s73 : Side := ⟨0.238769515732125,0.2387861569050625,0.00003475729204,0.00003493582822⟩
private def s74 : Side := ⟨0.087065484260875,0.0870821254338125,0.00009548965512,0.0000956260638⟩
private def s75 : Side := ⟨0.23873623338625,0.2387528745591875,0.00003476219972,0.00003494063616⟩
private def s76 : Side := ⟨0.08709876660675,0.087132048952625,0.00019100100698,0.00019104789749⟩
private def s77 : Side := ⟨0.2386696686945,0.238702951040375,0.00006967669958,0.00006976299207⟩
private def s78 : Side := ⟨0.08709876660675,0.0871154077796875,0.00009545317045,0.00009558952595⟩
private def s79 : Side := ⟨0.238702951040375,0.2387195922133125,0.00003476712019,0.00003494543402⟩
private def s80 : Side := ⟨0.087132048952625,0.0871486901255625,0.0000954166594,0.00009555307025⟩
private def s81 : Side := ⟨0.2386696686945,0.2386863098674375,0.00003477189375,0.00003495038149⟩
private def s82 : Side := ⟨0.0871653312985,0.087298460682,0.00076326277641,0.00076289239485⟩
private def s83 : Side := ⟨0.0871653312985,0.08723189599025,0.00038171510653,0.00038165362176⟩
private def s84 : Side := ⟨0.238536539311,0.23860310400275,0.00013949187841,0.00013952367871⟩
private def s85 : Side := ⟨0.0871653312985,0.087198613644375,0.00019085513502,0.0001909020696⟩
private def s86 : Side := ⟨0.23860310400275,0.238636386348625,0.00006969612348,0.00006978246587⟩
private def s87 : Side := ⟨0.0871653312985,0.0871819724714375,0.00009538019464,0.00009551662398⟩
private def s88 : Side := ⟨0.238636386348625,0.2386530275215625,0.00003477679104,0.00003495520795⟩
private def s89 : Side := ⟨0.087198613644375,0.0872152548173125,0.00009534374361,0.00009548021963⟩
private def s90 : Side := ⟨0.23860310400275,0.2386197451756875,0.00003478165234,0.00003496007311⟩
private def s91 : Side := ⟨0.08723189599025,0.087265178336125,0.0001907094745,0.00019075647536⟩
private def s92 : Side := ⟨0.238536539311,0.238569821656875,0.00006971557514,0.00006980193362⟩
private def s93 : Side := ⟨0.08723189599025,0.0872485371631875,0.00009530737809,0.00009544378537⟩
private def s94 : Side := ⟨0.238569821656875,0.2385864628298125,0.00003478660476,0.00003496484987⟩
private def s95 : Side := ⟨0.087265178336125,0.0872818195090625,0.00009527095961,0.00009540745958⟩
private def s96 : Side := ⟨0.238536539311,0.2385531804839375,0.00003479148863,0.00003496969789⟩
private def s97 : Side := ⟨0.087298460682,0.0874315900655,0.00076209938017,0.00076173019025⟩
private def s98 : Side := ⟨0.087298460682,0.08736502537375,0.00038113312237,0.00038107191888⟩
private def s99 : Side := ⟨0.2384034099275,0.23846997461925,0.00013956978609,0.00013960155733⟩
private def s100 : Side := ⟨0.087298460682,0.087331743027875,0.00019056404575,0.00019061109343⟩
private def s101 : Side := ⟨0.23846997461925,0.238503256965125,0.00006973506762,0.00006982138228⟩
private def s102 : Side := ⟨0.087298460682,0.0873151018549375,0.00009523461137,0.00009537111902⟩
private def s103 : Side := ⟨0.238503256965125,0.2385198981380625,0.00003479628769,0.00003497463343⟩
private def s104 : Side := ⟨0.087331743027875,0.0873483842008125,0.00009519829877,0.00009533479822⟩
private def s105 : Side := ⟨0.23846997461925,0.2384866157921875,0.000034801129,0.00003497952944⟩
private def s106 : Side := ⟨0.08736502537375,0.087398307719625,0.00019041883477,0.00019046593679⟩
private def s107 : Side := ⟨0.2384034099275,0.238436692273375,0.00006975454219,0.00006984087059⟩
private def s108 : Side := ⟨0.08736502537375,0.0873816665466875,0.00009516198662,0.0000952985323⟩
private def s109 : Side := ⟨0.238436692273375,0.2384533334463125,0.00003480599622,0.00003498440226⟩
private def s110 : Side := ⟨0.087398307719625,0.0874149488925625,0.00009512574427,0.00009526225186⟩
private def s111 : Side := ⟨0.2384034099275,0.2384200511004375,0.00003481087305,0.00003498926819⟩
private def s112 : Side := ⟨0.0874315900655,0.087564719449,0.00076093952671,0.00076057151973⟩
private def s113 : Side := ⟨0.0874315900655,0.08749815475725,0.00038055289344,0.00038049200323⟩
private def s114 : Side := ⟨0.238270280544,0.23833684523575,0.00013964777555,0.00013967952823⟩
private def s115 : Side := ⟨0.0874315900655,0.087464872411375,0.00019027384566,0.00019032100033⟩
private def s116 : Side := ⟨0.23833684523575,0.238370127581625,0.00006977401164,0.00006986038578⟩
private def s117 : Side := ⟨0.0874315900655,0.0874482312384375,0.00009508948301,0.00009522604553⟩
private def s118 : Side := ⟨0.238370127581625,0.2383867687545625,0.00003481574315,0.00003499414357⟩
private def s119 : Side := ⟨0.087464872411375,0.0874815135843125,0.00009505327118,0.00009518984492⟩
private def s120 : Side := ⟨0.23833684523575,0.2383534864086875,0.00003482073345,0.00003499890148⟩
private def s121 : Side := ⟨0.08749815475725,0.087531437103125,0.00019012910076,0.00019017626071⟩
private def s122 : Side := ⟨0.238270280544,0.238303562889875,0.00006979356022,0.00006987984363⟩
private def s123 : Side := ⟨0.08749815475725,0.0875147959301875,0.00009501712415,0.0000951536346⟩
private def s124 : Side := ⟨0.238303562889875,0.2383202040628125,0.00003482554114,0.00003500384471⟩
private def s125 : Side := ⟨0.087531437103125,0.0875480782760625,0.00009498095159,0.00009511750482⟩
private def s126 : Side := ⟨0.238270280544,0.2382869217169375,0.00003483043634,0.00003500870316⟩
private def s127 : Side := ⟨0.087564719449,0.0876978488325,0.00075978320221,0.00075941636486⟩
private def s128 : Side := ⟨0.087564719449,0.08763128414075,0.00037997443965,0.00037991383877⟩
private def s129 : Side := ⟨0.2381371511605,0.23820371585225,0.00013972584018,0.00013975759831⟩
private def s130 : Side := ⟨0.087564719449,0.087598001794875,0.00018998453545,0.00019003178152⟩
private def s131 : Side := ⟨0.23820371585225,0.238236998198125,0.00006981305719,0.00006989937488⟩
private def s132 : Side := ⟨0.087564719449,0.0875813606219375,0.00009494482041,0.00009508138862⟩
private def s133 : Side := ⟨0.238236998198125,0.2382536393710625,0.00003483525951,0.00003501363636⟩
private def s134 : Side := ⟨0.087598001794875,0.0876146429678125,0.00009490869183,0.00009504532471⟩
private def s135 : Side := ⟨0.23820371585225,0.2382203570251875,0.00003484013746,0.00003501851751⟩
private def s136 : Side := ⟨0.08763128414075,0.087664566486625,0.00018984020856,0.00018988750295⟩
private def s137 : Side := ⟨0.2381371511605,0.238170433506375,0.00006983258649,0.00006991889562⟩
private def s138 : Side := ⟨0.08763128414075,0.0876479253136875,0.00009487263183,0.00009500924706⟩
private def s139 : Side := ⟨0.238170433506375,0.2381870746793125,0.00003484505383,0.00003502336297⟩
private def s140 : Side := ⟨0.087664566486625,0.0876812076595625,0.00009483660063,0.00009497319538⟩
private def s141 : Side := ⟨0.2381371511605,0.2381537923334375,0.00003484999223,0.00003502818913⟩
private def s142 : Side := ⟨0.0876978488325,0.087830978216,0.00075863038257,0.00075826471767⟩
private def s143 : Side := ⟨0.0876978488325,0.08776441352425,0.00037939773094,0.00037933743949⟩
private def s144 : Side := ⟨0.238004021777,0.23807058646875,0.00013980400687,0.00013983574098⟩
private def s145 : Side := ⟨0.0876978488325,0.087731131178375,0.00018969611836,0.00018974342573⟩
private def s146 : Side := ⟨0.23807058646875,0.238103868814625,0.00006985216028,0.00006993839371⟩
private def s147 : Side := ⟨0.0876978488325,0.0877144900054375,0.00009480055789,0.00009493720994⟩
private def s148 : Side := ⟨0.238103868814625,0.2381205099875625,0.0000348547932,0.00003503315544⟩
private def s149 : Side := ⟨0.087731131178375,0.0877477723513125,0.00009476456816,0.00009490122614⟩
private def s150 : Side := ⟨0.23807058646875,0.2380872276416875,0.00003485972654,0.00003503799212⟩
private def s151 : Side := ⟨0.08776441352425,0.087797695870125,0.00018955222875,0.00018959958495⟩
private def s152 : Side := ⟨0.238004021777,0.238037304122875,0.00006987171904,0.00006995792868⟩
private def s153 : Side := ⟨0.08776441352425,0.0877810546971875,0.0000947285901,0.00009486528525⟩
private def s154 : Side := ⟨0.238037304122875,0.2380539452958125,0.00003486463278,0.00003504285863⟩
private def s155 : Side := ⟨0.087797695870125,0.0878143370430625,0.00009469268734,0.00009482932359⟩
private def s156 : Side := ⟨0.238004021777,0.2380206629499375,0.00003486949553,0.00003504777136⟩
private def s157 : Side := ⟨0.087830978216,0.0879641075995,0.0007574810542,0.00075711655989⟩
private def s158 : Side := ⟨0.087830978216,0.08789754290775,0.00037882276717,0.00037876278958⟩
private def s159 : Side := ⟨0.2378708923935,0.23793745708525,0.00013988226431,0.00013991396784⟩
private def s160 : Side := ⟨0.087830978216,0.087864260561875,0.00018940854835,0.000189455971⟩
private def s161 : Side := ⟨0.23793745708525,0.237970739431125,0.00006989127467,0.00006997748865⟩
private def s162 : Side := ⟨0.087830978216,0.0878476193889375,0.00009465676474,0.00009479343622⟩
private def s163 : Side := ⟨0.237970739431125,0.2379873806040625,0.00003487444143,0.00003505260368⟩
private def s164 : Side := ⟨0.087864260561875,0.0878809017348125,0.00009462088496,0.00009475756043⟩
private def s165 : Side := ⟨0.23793745708525,0.2379540982581875,0.00003487931104,0.00003505751502⟩
private def s166 : Side := ⟨0.08789754290775,0.087930825253625,0.00018926510426,0.0001893125558⟩
private def s167 : Side := ⟨0.2378708923935,0.237904174739375,0.00006991083892,0.00006999706189⟩
private def s168 : Side := ⟨0.08789754290775,0.0879141840806875,0.00009458500459,0.00009472173956⟩
private def s169 : Side := ⟨0.237904174739375,0.2379208159123125,0.00003488423095,0.0000350623788⟩
private def s170 : Side := ⟨0.087930825253625,0.0879474664265625,0.00009454918536,0.00009468591183⟩
private def s171 : Side := ⟨0.2378708923935,0.2378875335664375,0.00003488904177,0.0000350673544⟩
private def s172 : Side := ⟨0.0879641075995,0.088097236983,0.00075633520839,0.00075597186857⟩
private def s173 : Side := ⟨0.0879641075995,0.08803067229125,0.00037824955285,0.00037818986868⟩
private def s174 : Side := ⟨0.23773776301,0.23780432770175,0.0001399605989,0.00013999229278⟩
private def s175 : Side := ⟨0.0879641075995,0.087997389945375,0.00018912186288,0.00018916937195⟩
private def s176 : Side := ⟨0.23780432770175,0.237837610047625,0.00006993042336,0.00007001663685⟩
private def s177 : Side := ⟨0.0879641075995,0.0879807487724375,0.00009451338288,0.00009465012156⟩
private def s178 : Side := ⟨0.237837610047625,0.2378542512205625,0.00003489401299,0.00003507217235⟩
private def s179 : Side := ⟨0.087997389945375,0.0880140311183125,0.00009447760506,0.00009461436078⟩
private def s180 : Side := ⟨0.23780432770175,0.2378209688746875,0.00003489884229,0.00003507713495⟩
private def s181 : Side := ⟨0.08803067229125,0.088063954637125,0.00018897886198,0.00018902638071⟩
private def s182 : Side := ⟨0.23773776301,0.237771045355875,0.00006995003941,0.00007003620213⟩
private def s183 : Side := ⟨0.08803067229125,0.0880473134641875,0.00009444185935,0.00009457862198⟩
private def s184 : Side := ⟨0.237771045355875,0.2377876865288125,0.00003490379905,0.00003508197284⟩
private def s185 : Side := ⟨0.088063954637125,0.0880805958100625,0.00009440615272,0.00009454289813⟩
private def s186 : Side := ⟨0.23773776301,0.2377544041829375,0.00003490872392,0.00003508684536⟩
private def s187 : Side := ⟨0.088097236983,0.0882303663665,0.00075519282249,0.00075483063487⟩
private def s188 : Side := ⟨0.088097236983,0.08816380167475,0.00037767807163,0.00037761867737⟩
private def s189 : Side := ⟨0.2376046336265,0.23767119831825,0.00014003903042,0.00014007069632⟩
private def s190 : Side := ⟨0.088097236983,0.088130519328875,0.00018883605214,0.0001888836305⟩
private def s191 : Side := ⟨0.23767119831825,0.237704480664125,0.00006996962692,0.00007005581789⟩
private def s192 : Side := ⟨0.088097236983,0.0881138781559375,0.00009437043869,0.00009450723564⟩
private def s193 : Side := ⟨0.237704480664125,0.2377211218370625,0.00003491360046,0.00003509176895⟩
private def s194 : Side := ⟨0.088130519328875,0.0881471605018125,0.00009433477618,0.00009447157554⟩
private def s195 : Side := ⟨0.23767119831825,0.2376878394911875,0.00003491855505,0.00003509661724⟩
private def s196 : Side := ⟨0.08816380167475,0.088197084020625,0.00018869345542,0.00018874109829⟩
private def s197 : Side := ⟨0.2376046336265,0.237637915972375,0.00006998926845,0.0000700754016⟩
private def s198 : Side := ⟨0.08816380167475,0.0881804428476875,0.00009429911773,0.00009443596522⟩
private def s199 : Side := ⟨0.237637915972375,0.2376545571453125,0.00003492342838,0.00003510154953⟩
private def s200 : Side := ⟨0.088197084020625,0.0882137251935625,0.00009426352132,0.00009440034665⟩
private def s201 : Side := ⟨0.2376046336265,0.2376212747994375,0.00003492834681,0.00003510643947⟩
private def s202 : Side := ⟨0.0882303663665,0.08836349575,0.0007540538806,0.0007536928434⟩
private def s203 : Side := ⟨0.0882303663665,0.08829693105825,0.00037710831368,0.00037704920981⟩
private def s204 : Side := ⟨0.237471504243,0.23753806893475,0.00014011754057,0.00014014919705⟩
private def s205 : Side := ⟨0.0882303663665,0.088263648712375,0.00018855108616,0.00018859876877⟩
private def s206 : Side := ⟨0.23753806893475,0.237571351280625,0.00007000883218,0.00007009508508⟩
private def s207 : Side := ⟨0.0882303663665,0.0882470075394375,0.00009422793851,0.0000943647682⟩
private def s208 : Side := ⟨0.237571351280625,0.2375879924535625,0.00003493329383,0.00003511130357⟩
private def s209 : Side := ⟨0.088263648712375,0.0882802898853125,0.00009419237329,0.00009432922582⟩
private def s210 : Side := ⟨0.23753806893475,0.2375547101076875,0.0000349381102,0.00003511630106⟩
private def s211 : Side := ⟨0.08829693105825,0.088330213404125,0.00018840892434,0.00018845666098⟩
private def s212 : Side := ⟨0.237471504243,0.237504786588875,0.00007002847173,0.00007011471475⟩
private def s213 : Side := ⟨0.08829693105825,0.0883135722311875,0.00009415682924,0.00009429371587⟩
private def s214 : Side := ⟨0.237504786588875,0.2375214277618125,0.00003494306493,0.00003512116295⟩
private def s215 : Side := ⟨0.088330213404125,0.0883468545770625,0.00009412136248,0.00009425818218⟩
private def s216 : Side := ⟨0.237471504243,0.2374881454159375,0.00003494799876,0.00003512604849⟩
private def s217 : Side := ⟨0.08836349575,0.0884966251335,0.00075291836799,0.00075255847779⟩
private def s218 : Side := ⟨0.08836349575,0.08843006044175,0.00037654026335,0.00037648146607⟩
private def s219 : Side := ⟨0.2373383748595,0.23740493955125,0.00014019614438,0.00014022778024⟩
private def s220 : Side := ⟨0.08836349575,0.088396778095875,0.00018826699528,0.00018831474864⟩
private def s221 : Side := ⟨0.23740493955125,0.237438221897125,0.00007004812638,0.00007013435134⟩
private def s222 : Side := ⟨0.08836349575,0.0883801369229375,0.00009408586946,0.00009422272822⟩
private def s223 : Side := ⟨0.237438221897125,0.2374548630700625,0.00003495289518,0.00003513097419⟩
private def s224 : Side := ⟨0.088396778095875,0.0884134192688125,0.00009405040534,0.00009418729878⟩
private def s225 : Side := ⟨0.23740493955125,0.2374215807241875,0.00003495788037,0.00003513581388⟩
private def s226 : Side := ⟨0.08843006044175,0.088463342787625,0.00018812526342,0.00018817306633⟩
private def s227 : Side := ⟨0.2373383748595,0.237371657205375,0.00007006780665,0.00007015398435⟩
private def s228 : Side := ⟨0.08843006044175,0.0884467016146875,0.00009401497175,0.00009415189217⟩
private def s229 : Side := ⟨0.237371657205375,0.2373882983783125,0.00003496279512,0.00003514072676⟩
private def s230 : Side := ⟨0.088463342787625,0.0884799839605625,0.00009397956984,0.00009411650718⟩
private def s231 : Side := ⟨0.2373383748595,0.2373550160324375,0.00003496762292,0.00003514572934⟩
private def s232 : Side := ⟨0.0884966251335,0.088629754517,0.000751786272,0.00075142751979⟩
private def s233 : Side := ⟨0.0884966251335,0.08856318982525,0.00037597394001,0.00037591541132⟩
private def s234 : Side := ⟨0.237205245476,0.23727181016775,0.00014027485449,0.00014030643355⟩
private def s235 : Side := ⟨0.0884966251335,0.088529907479375,0.00018798373857,0.00018803160328⟩
private def s236 : Side := ⟨0.23727181016775,0.237305092513625,0.0000700875229,0.00007017360344⟩
private def s237 : Side := ⟨0.0884966251335,0.0885132663064375,0.00009394420026,0.0000940811431⟩
private def s238 : Side := ⟨0.237305092513625,0.2373217336865625,0.00003497263249,0.00003515055292⟩
private def s239 : Side := ⟨0.088529907479375,0.0885465486523125,0.0000939088632,0.00009404579968⟩
private def s240 : Side := ⟨0.23727181016775,0.2372884513406875,0.00003497752204,0.00003515549927⟩
private def s241 : Side := ⟨0.08856318982525,0.088596472171125,0.00018784244949,0.00018789032978⟩
private def s242 : Side := ⟨0.237205245476,0.237238527821875,0.00007010714278,0.00007019334096⟩
private def s243 : Side := ⟨0.08856318982525,0.0885798309981875,0.00009387355836,0.00009401047716⟩
private def s244 : Side := ⟨0.237238527821875,0.2372551689948125,0.00003498241764,0.00003516044233⟩
private def s245 : Side := ⟨0.088596472171125,0.0886131133440625,0.00009383823173,0.00009397522948⟩
private def s246 : Side := ⟨0.237205245476,0.2372218866489375,0.00003498730272,0.00003516539867⟩
private def s247 : Side := ⟨0.088629754517,0.0887628839005,0.00075065757637,0.00075029995493⟩
private def s248 : Side := ⟨0.088629754517,0.08869631920875,0.00037540930597,0.00037535106784⟩
private def s249 : Side := ⟨0.2370721160925,0.23713868078425,0.00014035364552,0.00014038518265⟩
private def s250 : Side := ⟨0.088629754517,0.088663036862875,0.00018770136405,0.00018774927699⟩
private def s251 : Side := ⟨0.23713868078425,0.237171963130125,0.00007012689023,0.00007021297302⟩
private def s252 : Side := ⟨0.088629754517,0.0886463956899375,0.00009380298852,0.00009393995139⟩
private def s253 : Side := ⟨0.237171963130125,0.2371886043030625,0.00003499230327,0.00003517024231⟩
private def s254 : Side := ⟨0.088663036862875,0.0886796780358125,0.00009376772047,0.00009390475107⟩
private def s255 : Side := ⟨0.23713868078425,0.2371553219571875,0.00003499726013,0.0000351751324⟩
private def s256 : Side := ⟨0.08869631920875,0.088729601554625,0.00018756046902,0.00018760845718⟩
private def s257 : Side := ⟨0.2370721160925,0.237105398438375,0.00007014656134,0.00007023270352⟩
private def s258 : Side := ⟨0.08869631920875,0.0887129603816875,0.00009373253194,0.00009386952412⟩
private def s259 : Side := ⟨0.237105398438375,0.2371220396113125,0.00003500215677,0.00003518008547⟩
private def s260 : Side := ⟨0.088729601554625,0.0887462427275625,0.00009369731362,0.00009383437977⟩
private def s261 : Side := ⟨0.2370721160925,0.2370887572654375,0.00003500711908,0.00003518497564⟩
private def s262 : Side := ⟨0.0887628839005,0.088896013284,0.00074953226209,0.00074917577167⟩
private def s263 : Side := ⟨0.0887628839005,0.08882944859225,0.00037484636041,0.00037478842116⟩
private def s264 : Side := ⟨0.236938986709,0.23700555140075,0.00014043248975,0.00014046405555⟩
private def s265 : Side := ⟨0.0887628839005,0.088796166246375,0.00018741979685,0.00018746783696⟩
private def s266 : Side := ⟨0.23700555140075,0.237038833746625,0.00007016630839,0.00007025238022⟩
private def s267 : Side := ⟨0.0887628839005,0.0887795250734375,0.00009366216898,0.00009379921451⟩
private def s268 : Side := ⟨0.237038833746625,0.2370554749195625,0.00003501198799,0.00003518996197⟩
private def s269 : Side := ⟨0.088796166246375,0.0888128074193125,0.00009362704105,0.00009376408524⟩
private def s270 : Side := ⟨0.23700555140075,0.2370221925736875,0.00003501688939,0.00003519491858⟩
private def s271 : Side := ⟨0.08882944859225,0.088862730938125,0.00018727934579,0.00018732741713⟩
private def s272 : Side := ⟨0.236938986709,0.236972269054875,0.00007018599856,0.00007027213594⟩
private def s273 : Side := ⟨0.08882944859225,0.0888460897651875,0.0000935919257,0.00009372899603⟩
private def s274 : Side := ⟨0.236972269054875,0.2369889102278125,0.00003502180664,0.00003519986211⟩
private def s275 : Side := ⟨0.088862730938125,0.0888793721110625,0.00009355687172,0.00009369389804⟩
private def s276 : Side := ⟨0.236938986709,0.2369556278819375,0.00003502672313,0.00003520480917⟩
private def s277 : Side := ⟨0.088896013284,0.0890291426675,0.00074841032171,0.00074805494711⟩
private def s278 : Side := ⟨0.088896013284,0.08896257797575,0.00037428510048,0.00037422745893⟩
private def s279 : Side := ⟨0.2368058573255,0.23687242201725,0.00014051146392,0.00014054297583⟩
private def s280 : Side := ⟨0.088896013284,0.088929295629875,0.00018713910645,0.00018718720613⟩
private def s281 : Side := ⟨0.23687242201725,0.236905704363125,0.00007020578372,0.00007029181885⟩
private def s282 : Side := ⟨0.088896013284,0.0889126544569375,0.00009352182065,0.00009365884966⟩
private def s283 : Side := ⟨0.236905704363125,0.2369223455360625,0.0000350317646,0.00003520963403⟩
private def s284 : Side := ⟨0.088929295629875,0.0889459368028125,0.00009348676691,0.00009362385641⟩
private def s285 : Side := ⟨0.23687242201725,0.2368890631901875,0.00003503662969,0.00003521463803⟩
private def s286 : Side := ⟨0.08896257797575,0.088995860321625,0.00018699906188,0.00018704721996⟩
private def s287 : Side := ⟨0.2368058573255,0.236839139671375,0.00007022553078,0.00007031156204⟩
private def s288 : Side := ⟨0.08896257797575,0.0889792191486875,0.00009345175791,0.00009358887083⟩
private def s289 : Side := ⟨0.236839139671375,0.2368557808443125,0.00003504158648,0.00003521955311⟩
private def s290 : Side := ⟨0.088995860321625,0.0890125014945625,0.00009341678718,0.00009355389933⟩
private def s291 : Side := ⟨0.2368058573255,0.2368224984984375,0.0000350466183,0.00003522439594⟩
private def s292 : Side := ⟨0.0890291426675,0.089162272051,0.00074729172682,0.00074693747946⟩
private def s293 : Side := ⟨0.0890291426675,0.08909570735925,0.00037372552217,0.00037366817005⟩
private def s294 : Side := ⟨0.236672727942,0.23673929263375,0.00014059049994,0.00014062201186⟩
private def s295 : Side := ⟨0.0890291426675,0.089062425013375,0.00018685924101,0.00018690742876⟩
private def s296 : Side := ⟨0.23673929263375,0.236772574979625,0.00007024524896,0.00007033135631⟩
private def s297 : Side := ⟨0.0890291426675,0.0890457838404375,0.00009338184776,0.00009351894881⟩
private def s298 : Side := ⟨0.236772574979625,0.2367892161525625,0.00003505142389,0.00003522946776⟩
private def s299 : Side := ⟨0.089062425013375,0.0890790661863125,0.00009334693221,0.00009348402665⟩
private def s300 : Side := ⟨0.23673929263375,0.2367559338066875,0.00003505641349,0.00003523435836⟩
private def s301 : Side := ⟨0.08909570735925,0.089128989705125,0.00018671961182,0.0001867678636⟩
private def s302 : Side := ⟨0.236672727942,0.236706010287875,0.00007026501842,0.00007035112153⟩
private def s303 : Side := ⟨0.08909570735925,0.0891123485321875,0.00009331203262,0.0000934491407⟩
private def s304 : Side := ⟨0.236706010287875,0.2367226514608125,0.00003506142813,0.0000352392267⟩
private def s305 : Side := ⟨0.089128989705125,0.0891456308780625,0.0000932771406,0.00009341429929⟩
private def s306 : Side := ⟨0.236672727942,0.2366893691149375,0.00003506630888,0.0000352442317⟩
private def s307 : Side := ⟨0.089162272051,0.0892954014345,0.00074617647581,0.00074582334035⟩
private def s308 : Side := ⟨0.089162272051,0.08922883674275,0.00037316762124,0.00037311054374⟩
private def s309 : Side := ⟨0.2365395985585,0.23660616325025,0.00014066963411,0.00014070112765⟩
private def s310 : Side := ⟨0.089162272051,0.089195554396875,0.00018658021504,0.00018662848283⟩
private def s311 : Side := ⟨0.23660616325025,0.236639445596125,0.00007028484796,0.00007037084892⟩
private def s312 : Side := ⟨0.089162272051,0.0891789132239375,0.00009324230085,0.00009337945767⟩
private def s313 : Side := ⟨0.236639445596125,0.2366560867690625,0.00003507132355,0.00003524910557⟩
private def s314 : Side := ⟨0.089195554396875,0.0892121955698125,0.00009320745048,0.00009334467866⟩
private def s315 : Side := ⟨0.23660616325025,0.2366228044231875,0.00003507617102,0.00003525414941⟩
private def s316 : Side := ⟨0.08922883674275,0.089262119088625,0.00018644100361,0.00018648933256⟩
private def s317 : Side := ⟨0.2365395985585,0.236572880904375,0.0000703046041,0.00007039067196⟩
private def s318 : Side := ⟨0.08922883674275,0.0892454779156875,0.0000931726869,0.00009330986481⟩
private def s319 : Side := ⟨0.236572880904375,0.2365895220773125,0.00003508111901,0.00003525909552⟩
private def s320 : Side := ⟨0.089262119088625,0.0892787602615625,0.00009313789262,0.00009327513353⟩
private def s321 : Side := ⟨0.2365395985585,0.2365562397314375,0.00003508615078,0.00003526396064⟩
private def s322 : Side := ⟨0.0892954014345,0.089428530818,0.00074506454788,0.00074471252075⟩
private def s323 : Side := ⟨0.0892954014345,0.08936196612625,0.00037261138071,0.00037255458204⟩
private def s324 : Side := ⟨0.236406469175,0.23647303386675,0.00014074886474,0.00014078032519⟩
private def s325 : Side := ⟨0.0892954014345,0.089328683780375,0.00018630200338,0.00018635038602⟩
private def s326 : Side := ⟨0.23647303386675,0.236506316212625,0.00007032443758,0.00007041043995⟩
private def s327 : Side := ⟨0.0892954014345,0.0893120426074375,0.00009310316418,0.00009324038824⟩
private def s328 : Side := ⟨0.236506316212625,0.2365229573855625,0.00003509110745,0.00003526890364⟩
private def s329 : Side := ⟨0.089328683780375,0.0893453249533125,0.00009306843674,0.00009320569371⟩
private def s330 : Side := ⟨0.23647303386675,0.2364896750396875,0.00003509597236,0.00003527394118⟩
private def s331 : Side := ⟨0.08936196612625,0.089395248472125,0.00018616323284,0.0001862116238⟩
private def s332 : Side := ⟨0.236406469175,0.236439751520875,0.00007034421466,0.00007043028663⟩
private def s333 : Side := ⟨0.08936196612625,0.0893786072991875,0.00009303375232,0.00009317100787⟩
private def s334 : Side := ⟨0.236439751520875,0.2364563926938125,0.00003510101299,0.0000352788058⟩
private def s335 : Side := ⟨0.089395248472125,0.0894118896450625,0.00009299909878,0.0000931363428⟩
private def s336 : Side := ⟨0.236406469175,0.2364231103479375,0.00003510592842,0.0000352837984⟩
private def s337 : Side := ⟨0.089428530818,0.0895616602015,0.00074395593075,0.0007436050033⟩
private def s338 : Side := ⟨0.089428530818,0.08949509550975,0.00037205678506,0.00037200028562⟩
private def s339 : Side := ⟨0.2362733397915,0.23633990448325,0.0001408281877,0.00014085960891⟩
private def s340 : Side := ⟨0.089428530818,0.089461813163875,0.00018602464936,0.00018607308759⟩
private def s341 : Side := ⟨0.23633990448325,0.236373186829125,0.00007036408567,0.00007045006171⟩
private def s342 : Side := ⟨0.089428530818,0.0894451719909375,0.00009296446355,0.00009310171101⟩
private def s343 : Side := ⟨0.236373186829125,0.2363898280020625,0.00003511098605,0.0000352886516⟩
private def s344 : Side := ⟨0.089461813163875,0.0894784543368125,0.00009292983353,0.00009306712554⟩
private def s345 : Side := ⟨0.23633990448325,0.2363565456561875,0.00003511588504,0.00003529366622⟩
private def s346 : Side := ⟨0.08949509550975,0.089528377855625,0.00018588625661,0.0001859347728⟩
private def s347 : Side := ⟨0.2362733397915,0.236306622137375,0.00007038391665,0.00007046989915⟩
private def s348 : Side := ⟨0.08949509550975,0.0895117366826875,0.00009289524898,0.00009303254608⟩
private def s349 : Side := ⟨0.236306622137375,0.2363232633103125,0.00003512089271,0.00003529857496⟩
private def s350 : Side := ⟨0.089528377855625,0.0895450190285625,0.0000928606959,0.00009299798657⟩
private def s351 : Side := ⟨0.2362733397915,0.2362899809644375,0.00003512585029,0.00003530353658⟩
private def s352 : Side := ⟨0.0895616602015,0.089694789585,0.00074285060136,0.00074250078158⟩
private def s353 : Side := ⟨0.0895616602015,0.08962822489325,0.00037150384809,0.00037144762594⟩
private def s354 : Side := ⟨0.236140210408,0.23620677509975,0.00014090759652,0.00014093898558⟩
private def s355 : Side := ⟨0.0895616602015,0.089594942547375,0.00018574810469,0.00018579662843⟩
private def s356 : Side := ⟨0.23620677509975,0.236240057445625,0.00007040378654,0.00007048972004⟩
private def s357 : Side := ⟨0.0895616602015,0.0895783013744375,0.00009282615985,0.00009296346139⟩
private def s358 : Side := ⟨0.236240057445625,0.2362566986185625,0.00003513074102,0.00003530856784⟩
private def s359 : Side := ⟨0.089594942547375,0.0896115837203125,0.00009279162589,0.00009292898542⟩
private def s360 : Side := ⟨0.23620677509975,0.2362234162726875,0.00003513569013,0.00003531354352⟩
private def s361 : Side := ⟨0.08962822489325,0.089661507239125,0.0001856101288,0.00018565871834⟩
private def s362 : Side := ⟨0.236140210408,0.236173492753875,0.00007042363216,0.00007050958757⟩
private def s363 : Side := ⟨0.08962822489325,0.0896448660661875,0.00009275713247,0.00009289452016⟩
private def s364 : Side := ⟨0.236173492753875,0.2361901339268125,0.0000351406808,0.00003531848044⟩
private def s365 : Side := ⟨0.089661507239125,0.0896781484120625,0.00009272271765,0.0000928600275⟩
private def s366 : Side := ⟨0.236140210408,0.2361568515809375,0.00003514569625,0.00003532339538⟩
private def s367 : Side := ⟨0.089694789585,0.0898279189685,0.00074174856044,0.00074139982559⟩
private def s368 : Side := ⟨0.089694789585,0.08976135427675,0.00037095254659,0.00037089661153⟩
private def s369 : Side := ⟨0.2360070810245,0.23607364571625,0.00014098708228,0.00014101846442⟩
private def s370 : Side := ⟨0.089694789585,0.089728071930875,0.00018547236441,0.00018552100616⟩
private def s371 : Side := ⟨0.23607364571625,0.236106928062125,0.00007044346116,0.00007052949411⟩
private def s372 : Side := ⟨0.089694789585,0.0897114307579375,0.00009268825734,0.00009282563145⟩
private def s373 : Side := ⟨0.236106928062125,0.2361235692350625,0.00003515057778,0.00003532844703⟩
private def s374 : Side := ⟨0.089728071930875,0.0897447131038125,0.00009265384256,0.00009279124095⟩
private def s375 : Side := ⟨0.23607364571625,0.2360902868891875,0.00003515559239,0.00003533336841⟩
private def s376 : Side := ⟨0.08976135427675,0.089794636622625,0.00018533481284,0.00018538348966⟩
private def s377 : Side := ⟨0.2360070810245,0.236040363370375,0.00007046335196,0.00007054936127⟩
private def s378 : Side := ⟨0.08976135427675,0.0897779954496875,0.00009261945609,0.00009275687316⟩
private def s379 : Side := ⟨0.236040363370375,0.2360570045433125,0.00003516058137,0.00003533831822⟩
private def s380 : Side := ⟨0.089794636622625,0.0898112777955625,0.0000925851342,0.00009272249176⟩
private def s381 : Side := ⟨0.2360070810245,0.2360237221974375,0.00003516552792,0.00003534331326⟩
private def s382 : Side := ⟨0.0898279189685,0.089961048352,0.00074064977949,0.00074030213469⟩
private def s383 : Side := ⟨0.0898279189685,0.08989448366025,0.00037040288847,0.00037034721991⟩
private def s384 : Side := ⟨0.235873951641,0.23594051633275,0.00014106666914,0.00014109802158⟩
private def s385 : Side := ⟨0.0898279189685,0.089861201314375,0.00018519746813,0.00018524617389⟩
private def s386 : Side := ⟨0.23594051633275,0.235973798678625,0.00007048324095,0.00007056925267⟩
private def s387 : Side := ⟨0.0898279189685,0.0898445601414375,0.0000925507508,0.00009268822276⟩
private def s388 : Side := ⟨0.235973798678625,0.2359904398515625,0.00003517055705,0.00003534822853⟩
private def s389 : Side := ⟨0.089861201314375,0.0898778424873125,0.00009251644919,0.00009265392283⟩
private def s390 : Side := ⟨0.23594051633275,0.2359571575056875,0.00003517551011,0.00003535322267⟩
private def s391 : Side := ⟨0.08989448366025,0.089927766006125,0.00018506031701,0.00018510907121⟩
private def s392 : Side := ⟨0.235873951641,0.235907233986875,0.00007050320619,0.00007058909028⟩
private def s393 : Side := ⟨0.08989448366025,0.0899111248331875,0.00009248221037,0.00009261961091⟩
private def s394 : Side := ⟨0.235907233986875,0.2359238751598125,0.00003518051208,0.00003535817071⟩
private def s395 : Side := ⟨0.089927766006125,0.0899444071790625,0.00009244790673,0.00009258541453⟩
private def s396 : Side := ⟨0.235873951641,0.2358905928139375,0.00003518554608,0.00003536308953⟩
private def s397 : Side := ⟨0.089961048352,0.0900941777355,0.00073955424879,0.00073920768966⟩
private def s398 : Side := ⟨0.089961048352,0.09002761304375,0.0003698548462,0.0003697994641⟩
private def s399 : Side := ⟨0.2357408222575,0.23580738694925,0.00014114634332,0.00014117767114⟩
private def s400 : Side := ⟨0.089961048352,0.089994330697875,0.00018492336601,0.00018497217419⟩
private def s401 : Side := ⟨0.23580738694925,0.235840669295125,0.00007052311291,0.00007060900887⟩
private def s402 : Side := ⟨0.089961048352,0.0899776895249375,0.0000924136804,0.00009255119153⟩
private def s403 : Side := ⟨0.235840669295125,0.2358573104680625,0.00003519045354,0.00003536813769⟩
private def s404 : Side := ⟨0.089994330697875,0.0900109718708125,0.00009237951097,0.00009251696226⟩
private def s405 : Side := ⟨0.23580738694925,0.2358240281221875,0.00003519550107,0.0000353730486⟩
private def s406 : Side := ⟨0.09002761304375,0.090060895389625,0.00018478664148,0.00018483545559⟩
private def s407 : Side := ⟨0.2357408222575,0.235774104603375,0.00007054303888,0.0000706289307⟩
private def s408 : Side := ⟨0.09002761304375,0.0900442542166875,0.00009234532346,0.00009248280163⟩
private def s409 : Side := ⟨0.235774104603375,0.2357907457763125,0.00003520038838,0.00003537812253⟩
private def s410 : Side := ⟨0.090060895389625,0.0900775365625625,0.00009231115058,0.00009244867688⟩
private def s411 : Side := ⟨0.2357408222575,0.2357574634304375,0.00003520538199,0.00003538309298⟩
private def s412 : Side := ⟨0.0900941777355,0.090227307119,0.00073846195129,0.00073811647877⟩
private def s413 : Side := ⟨0.0900941777355,0.09016074242725,0.00036930842521,0.00036925332427⟩
private def s414 : Side := ⟨0.235607692874,0.23567425756575,0.00014122608867,0.00014125742955⟩
private def s415 : Side := ⟨0.0900941777355,0.090127460081375,0.00018465010853,0.00018469894939⟩
private def s416 : Side := ⟨0.23567425756575,0.235707539911625,0.00007056299081,0.00007064884908⟩
private def s417 : Side := ⟨0.0900941777355,0.0901108189084375,0.00009227702464,0.00009241455565⟩
private def s418 : Side := ⟨0.235707539911625,0.2357241810845625,0.000035210465,0.00003538797685⟩
private def s419 : Side := ⟨0.090127460081375,0.0901441012543125,0.0000922429234,0.00009238046012⟩
private def s420 : Side := ⟨0.23567425756575,0.2356908987386875,0.00003521533722,0.00003539307431⟩
private def s421 : Side := ⟨0.09016074242725,0.090194024773125,0.00018451375207,0.00018456266978⟩
private def s422 : Side := ⟨0.235607692874,0.235640975219875,0.00007058290442,0.0000706688283⟩
private def s423 : Side := ⟨0.09016074242725,0.0901773836001875,0.00009220882411,0.00009234641298⟩
private def s424 : Side := ⟨0.235640975219875,0.2356576163928125,0.00003522040668,0.00003539797736⟩
private def s425 : Side := ⟨0.090194024773125,0.0902106659460625,0.00009217481198,0.00009231232898⟩
private def s426 : Side := ⟨0.235607692874,0.2356243340469375,0.00003522537323,0.00003540298613⟩
private def s427 : Side := ⟨0.090227307119,0.0903604365025,0.0007373728838,0.00073702847662⟩
private def s428 : Side := ⟨0.090227307119,0.09029387181075,0.00036876362422,0.00036870878738⟩
private def s429 : Side := ⟨0.2354745634905,0.23554112818225,0.00014130595739,0.00014133724493⟩
private def s430 : Side := ⟨0.090227307119,0.090260589464875,0.00018437763116,0.00018442655683⟩
private def s431 : Side := ⟨0.23554112818225,0.235574410528125,0.00007060285694,0.00007068879116⟩
private def s432 : Side := ⟨0.090227307119,0.0902439482919375,0.00009214075497,0.00009227834008⟩
private def s433 : Side := ⟨0.235574410528125,0.2355910517010625,0.00003523036157,0.00003540797593⟩
private def s434 : Side := ⟨0.090260589464875,0.0902772306378125,0.0000921067374,0.00009224436192⟩
private def s435 : Side := ⟨0.23554112818225,0.2355577693551875,0.00003523535478,0.00003541296368⟩
private def s436 : Side := ⟨0.09029387181075,0.090327154156625,0.00018424168935,0.00018429066608⟩
private def s437 : Side := ⟨0.2354745634905,0.235507845836375,0.0000706228546,0.00007070873145⟩
private def s438 : Side := ⟨0.09029387181075,0.0903105129836875,0.00009207278902,0.0000922103647⟩
private def s439 : Side := ⟨0.235507845836375,0.2355244870093125,0.00003524033595,0.00003541796629⟩
private def s440 : Side := ⟨0.090327154156625,0.0903437953295625,0.00009203883056,0.00009217642762⟩
private def s441 : Side := ⟨0.2354745634905,0.2354912046634375,0.00003524528815,0.00003542300069⟩
private def s442 : Side := ⟨0.0903604365025,0.090493565886,0.00073628701713,0.00073594368394⟩
private def s443 : Side := ⟨0.0903604365025,0.09042700119425,0.00036822042247,0.00036816585994⟩
private def s444 : Side := ⟨0.235341434107,0.23540799879875,0.00014138589305,0.000141417174⟩
private def s445 : Side := ⟨0.0903604365025,0.090393718848375,0.0001841059444,0.00018415497889⟩
private def s446 : Side := ⟨0.23540799879875,0.235441281144625,0.00007064283272,0.00007072871386⟩
private def s447 : Side := ⟨0.0903604365025,0.0903770776754375,0.00009200489085,0.0000921425218⟩
private def s448 : Side := ⟨0.235441281144625,0.2354579223175625,0.00003525033595,0.00003542794232⟩
private def s449 : Side := ⟨0.090393718848375,0.0904103600213125,0.00009197099831,0.00009210861877⟩
private def s450 : Side := ⟨0.23540799879875,0.2354246399716875,0.00003525532091,0.00003543294961⟩
private def s451 : Side := ⟨0.09042700119425,0.090460283540125,0.00018397040701,0.00018401948368⟩
private def s452 : Side := ⟨0.235341434107,0.235374716452875,0.00007066286797,0.00007074866175⟩
private def s453 : Side := ⟨0.09042700119425,0.0904436423671875,0.00009193712658,0.00009207474483⟩
private def s454 : Side := ⟨0.235374716452875,0.2353913576258125,0.00003526036755,0.00003543789805⟩
private def s455 : Side := ⟨0.090460283540125,0.0904769247130625,0.00009190324887,0.00009204092671⟩
private def s456 : Side := ⟨0.235341434107,0.2353580752799375,0.00003526531746,0.00003544294604⟩
private def s457 : Side := ⟨0.090493565886,0.0906266952695,0.00073520434438,0.00073486207937⟩
private def s458 : Side := ⟨0.090493565886,0.09056013057775,0.00036767882129,0.00036762452647⟩
private def s459 : Side := ⟨0.2352083047235,0.23527486941525,0.00014146594291,0.00014149716982⟩
private def s460 : Side := ⟨0.090493565886,0.090526848231875,0.00018383508085,0.0001838841759⟩
private def s461 : Side := ⟨0.23527486941525,0.235308151761125,0.00007068282469,0.00007076871078⟩
private def s462 : Side := ⟨0.090493565886,0.0905102070589375,0.00009186944664,0.00009200708291⟩
private def s463 : Side := ⟨0.235308151761125,0.2353247929340625,0.00003527029514,0.00003544796909⟩
private def s464 : Side := ⟨0.090526848231875,0.0905434894048125,0.00009183563784,0.00009197329541⟩
private def s465 : Side := ⟨0.23527486941525,0.2352915105881875,0.00003527542499,0.00003545284281⟩
private def s466 : Side := ⟨0.09056013057775,0.090593412923625,0.00018369993534,0.00018374908524⟩
private def s467 : Side := ⟨0.2352083047235,0.235241587069375,0.00007070284995,0.00007078871392⟩
private def s468 : Side := ⟨0.09056013057775,0.0905767717506875,0.0000918018487,0.00009193953793⟩
private def s469 : Side := ⟨0.235241587069375,0.2352582282423125,0.00003528040724,0.00003545786695⟩
private def s470 : Side := ⟨0.090593412923625,0.0906100540965625,0.00009176810506,0.00009190578458⟩
private def s471 : Side := ⟨0.2352083047235,0.2352249458964375,0.00003528536631,0.0000354629171⟩
private def s472 : Side := ⟨0.0906266952695,0.090759824653,0.00073412485472,0.00073378364564⟩
private def s473 : Side := ⟨0.0906266952695,0.09069325996125,0.00036713880414,0.00036708478943⟩
private def s474 : Side := ⟨0.23507517534,0.23514174003175,0.00014154604571,0.00014157729394⟩
private def s475 : Side := ⟨0.0906266952695,0.090659977615375,0.00018356498725,0.00018361419406⟩
private def s476 : Side := ⟨0.23514174003175,0.235175022377625,0.00007072287851,0.00007080873642⟩
private def s477 : Side := ⟨0.0906266952695,0.0906433364424375,0.00009173437786,0.00009187206436⟩
private def s478 : Side := ⟨0.235175022377625,0.2351916635505625,0.00003529042656,0.00003546786891⟩
private def s479 : Side := ⟨0.090659977615375,0.0906766187883125,0.00009170063761,0.0000918384067⟩
private def s480 : Side := ⟨0.23514174003175,0.2351583812046875,0.00003529542963,0.00003547288073⟩
private def s481 : Side := ⟨0.09069325996125,0.090726542307125,0.00018343024638,0.00018347949169⟩
private def s482 : Side := ⟨0.23507517534,0.235108457685875,0.0000707429157,0.00007082877297⟩
private def s483 : Side := ⟨0.09069325996125,0.0907099011341875,0.00009166696332,0.00009180473255⟩
private def s484 : Side := ⟨0.235108457685875,0.2351250988588125,0.00003530035855,0.00003547796953⟩
private def s485 : Side := ⟨0.090726542307125,0.0907431834800625,0.00009163332464,0.0000917710722⟩
private def s486 : Side := ⟨0.23507517534,0.2350918165129375,0.00003530547887,0.00003548286978⟩
private def s487 : Side := ⟨0.090759824653,0.0908929540365,0.00073304852731,0.00073270837564⟩
private def s488 : Side := ⟨0.090759824653,0.09082638934475,0.00036660037831,0.00036654662755⟩
private def s489 : Side := ⟨0.2349420459565,0.23500861064825,0.00014162627907,0.00014165746907⟩
private def s490 : Side := ⟨0.090759824653,0.090793106998875,0.00018329571558,0.00018334497441⟩
private def s491 : Side := ⟨0.23500861064825,0.235041892994125,0.00007076296666,0.00007084881845⟩
private def s492 : Side := ⟨0.090759824653,0.0907764658259375,0.00009159969073,0.00009173745643⟩
private def s493 : Side := ⟨0.235041892994125,0.2350585341670625,0.000035310491,0.00003548788105⟩
private def s494 : Side := ⟨0.090793106998875,0.0908097481718125,0.00009156608485,0.00009170386193⟩
private def s495 : Side := ⟨0.23500861064825,0.2350252518211875,0.00003531551918,0.00003549287911⟩
private def s496 : Side := ⟨0.09082638934475,0.090859671690625,0.00018316136344,0.00018321067275⟩
private def s497 : Side := ⟨0.2349420459565,0.234975328302375,0.0000707830364,0.00007086886787⟩
private def s498 : Side := ⟨0.09082638934475,0.0908430305176875,0.00009153252984,0.00009167026581⟩
private def s499 : Side := ⟨0.234975328302375,0.2349919694753125,0.00003532054638,0.00003549788099⟩
private def s500 : Side := ⟨0.090859671690625,0.0908763128635625,0.00009149893895,0.00009163675475⟩
private def s501 : Side := ⟨0.2349420459565,0.2349586871294375,0.00003532555556,0.00003550290373⟩
private def s502 : Side := ⟨0.0908929540365,0.09102608342,0.00073197535258,0.00073163625117⟩
private def s503 : Side := ⟨0.0908929540365,0.09095951872825,0.00036606352125,0.00036601004946⟩
private def s504 : Side := ⟨0.234808916573,0.23487548126475,0.00014170657685,0.00014173776164⟩
private def s505 : Side := ⟨0.0908929540365,0.090926236382375,0.00018302720616,0.00018307656965⟩
private def s506 : Side := ⟨0.23487548126475,0.234908763610625,0.00007080312977,0.0000708889164⟩
private def s507 : Side := ⟨0.0908929540365,0.0909095952094375,0.00009146538873,0.00009160325216⟩
private def s508 : Side := ⟨0.234908763610625,0.2349254047835625,0.00003533052967,0.00003550796438⟩
private def s509 : Side := ⟨0.090926236382375,0.0909428775553125,0.00009143190078,0.00009156973639⟩
private def s510 : Side := ⟨0.23487548126475,0.2348921224376875,0.00003533559282,0.00003551293884⟩
private def s511 : Side := ⟨0.09095951872825,0.090992801074125,0.00018289325304,0.00018294265495⟩
private def s512 : Side := ⟨0.234808916573,0.234842198918875,0.00007082318089,0.00007090902993⟩
private def s513 : Side := ⟨0.09095951872825,0.0909761599011875,0.00009139844163,0.00009153624085⟩
private def s514 : Side := ⟨0.234842198918875,0.2348588400918125,0.0000353405868,0.00003551798531⟩
private def s515 : Side := ⟨0.090992801074125,0.0910094422470625,0.00009136497731,0.00009150279945⟩
private def s516 : Side := ⟨0.234808916573,0.2348255577459375,0.00003534563565,0.00003552297976⟩
private def s517 : Side := ⟨0.09102608342,0.0911592128035,0.00073090531262,0.00073056726252⟩
private def s518 : Side := ⟨0.09102608342,0.09109264811175,0.00036552823587,0.00036547503843⟩
private def s519 : Side := ⟨0.2346757871895,0.23474235188125,0.00014178697639,0.00014181813463⟩
private def s520 : Side := ⟨0.09102608342,0.091059365765875,0.00018275950651,0.00018280892536⟩
private def s521 : Side := ⟨0.23474235188125,0.234775634227125,0.0000708433354,0.00007092906286⟩
private def s522 : Side := ⟨0.09102608342,0.0910427245929375,0.0000913315281,0.00009146939186⟩
private def s523 : Side := ⟨0.234775634227125,0.2347922754000625,0.00003535058121,0.00003552808034⟩
private def s524 : Side := ⟨0.091059365765875,0.0910760069388125,0.00009129811388,0.00009143599815⟩
private def s525 : Side := ⟨0.23474235188125,0.2347589930541875,0.00003535568856,0.00003553302199⟩
private def s526 : Side := ⟨0.09109264811175,0.091125930457625,0.00018262593474,0.00018267541184⟩
private def s527 : Side := ⟨0.2346757871895,0.234709069535375,0.00007086345659,0.0000709491519⟩
private def s528 : Side := ⟨0.09109264811175,0.0911092892846875,0.00009126475411,0.00009140259881⟩
private def s529 : Side := ⟨0.234709069535375,0.2347257107083125,0.00003536065845,0.00003553810394⟩
private def s530 : Side := ⟨0.091125930457625,0.0911425716305625,0.00009123135834,0.00009136928422⟩
private def s531 : Side := ⟨0.2346757871895,0.2346924283624375,0.0000353657559,0.00003554306119⟩
private def s532 : Side := ⟨0.0911592128035,0.091292342187,0.00072983840243,0.00072950138725⟩
private def s533 : Side := ⟨0.0911592128035,0.09122577749525,0.00036499452418,0.00036494157871⟩
private def s534 : Side := ⟨0.234542657806,0.23460922249775,0.0001418674772,0.00014189858884⟩
private def s535 : Side := ⟨0.0911592128035,0.091192495149375,0.00018249255374,0.00018254209753⟩
private def s536 : Side := ⟨0.23460922249775,0.234642504843625,0.0000708835487,0.00007096929283⟩
private def s537 : Side := ⟨0.0911592128035,0.0911758539764375,0.00009119805469,0.00009133592623⟩
private def s538 : Side := ⟨0.234642504843625,0.2346591460165625,0.00003537068172,0.00003554819291⟩
private def s539 : Side := ⟨0.091192495149375,0.0912091363223125,0.00009116469701,0.00009130267091⟩
private def s540 : Side := ⟨0.23460922249775,0.2346258636706875,0.00003537584185,0.00003555309319⟩
private def s541 : Side := ⟨0.09122577749525,0.091259059841125,0.00018235940014,0.00018240894496⟩
private def s542 : Side := ⟨0.234542657806,0.234575940151875,0.00007090368633,0.00007098941108⟩
private def s543 : Side := ⟨0.09122577749525,0.0912424186681875,0.00009113141265,0.00009126939088⟩
private def s544 : Side := ⟨0.234575940151875,0.2345925813248125,0.00003538079615,0.00003555820214⟩
private def s545 : Side := ⟨0.091259059841125,0.0912757010140625,0.00009109816418,0.00009123612351⟩
private def s546 : Side := ⟨0.234542657806,0.2345592989789375,0.0000353858095,0.0000355632549⟩
private def s547 : Side := ⟨0.091292342187,0.0914254715705,0.00072877459657,0.00072843862349⟩
private def s548 : Side := ⟨0.091292342187,0.09135890687875,0.00036446236062,0.00036440968218⟩
private def s549 : Side := ⟨0.2344095284225,0.23447609311425,0.00014194804111,0.00014197916274⟩
private def s550 : Side := ⟨0.091292342187,0.091325624532875,0.00018222642152,0.00018227600568⟩
private def s551 : Side := ⟨0.23447609311425,0.234509375460125,0.00007092380288,0.00007100957326⟩
private def s552 : Side := ⟨0.091292342187,0.0913089833599375,0.00009106491368,0.00009120290666⟩
private def s553 : Side := ⟨0.234509375460125,0.2345260166330625,0.00003539086472,0.00003556826865⟩
private def s554 : Side := ⟨0.091325624532875,0.0913422657058125,0.00009103173253,0.00009116966891⟩
private def s555 : Side := ⟨0.23447609311425,0.2344927342871875,0.00003539594466,0.00003557326054⟩
private def s556 : Side := ⟨0.09135890687875,0.091392189224625,0.00018209361344,0.00018214328328⟩
private def s557 : Side := ⟨0.2344095284225,0.234442810768375,0.00007094397259,0.00007102970516⟩
private def s558 : Side := ⟨0.09135890687875,0.0913755480516875,0.00009099852707,0.00009113650385⟩
private def s559 : Side := ⟨0.234442810768375,0.2344594519413125,0.00003540103216,0.00003557824773⟩
private def s560 : Side := ⟨0.091392189224625,0.0914088303975625,0.00009096536785,0.00009110334089⟩
private def s561 : Side := ⟨0.2344095284225,0.2344261695954375,0.00003540596919,0.00003558338824⟩
private def s562 : Side := ⟨0.0914254715705,0.091558600954,0.000727713891,0.00072737894816⟩
private def s563 : Side := ⟨0.0914254715705,0.09149203626225,0.00036393174762,0.00036387933283⟩
private def s564 : Side := ⟨0.234276399039,0.23434296373075,0.00014202873315,0.00014205979163⟩
private def s565 : Side := ⟨0.0914254715705,0.091458753916375,0.00018196104709,0.00018201070575⟩
private def s566 : Side := ⟨0.23434296373075,0.234376246076625,0.00007096412858,0.00007104987367⟩
private def s567 : Side := ⟨0.0914254715705,0.0914421127434375,0.00009093221524,0.0000910702196⟩
private def s568 : Side := ⟨0.234376246076625,0.2343928872495625,0.00003541102034,0.0000355884175⟩
private def s569 : Side := ⟨0.091458753916375,0.0914753950893125,0.00009089908405,0.00009103712512⟩
private def s570 : Side := ⟨0.23434296373075,0.2343596049036875,0.0000354161684,0.00003559335272⟩
private def s571 : Side := ⟨0.09149203626225,0.091525318608125,0.00018182862209,0.00018187837259⟩
private def s572 : Side := ⟨0.234276399039,0.234309681384875,0.00007098434473,0.00007107000494⟩
private def s573 : Side := ⟨0.09149203626225,0.0915086774351875,0.00009086598872,0.00009100404296⟩
private def s574 : Side := ⟨0.234309681384875,0.2343263225578125,0.00003542111453,0.00003559849272⟩
private def s575 : Side := ⟨0.091525318608125,0.0915419597810625,0.00009083294328,0.00009097095904⟩
private def s576 : Side := ⟨0.234276399039,0.2342930402119375,0.000035426264,0.00003560343226⟩
private def s577 : Side := ⟨0.091558600954,0.0916917303375,0.00072665626274,0.00072632235725⟩
private def s578 : Side := ⟨0.091558600954,0.09162516564575,0.00036340267534,0.00036335052699⟩
private def s579 : Side := ⟨0.2341432696555,0.23420983434725,0.00014210947497,0.00014214055415⟩
private def s580 : Side := ⟨0.091558600954,0.091591883299875,0.00018169642368,0.00018174619775⟩
private def s581 : Side := ⟨0.23420983434725,0.234243116693125,0.00007100448352,0.00007109023649⟩
private def s582 : Side := ⟨0.091558600954,0.0915752421269375,0.00009079990635,0.00009093791468⟩
private def s583 : Side := ⟨0.234243116693125,0.2342597578660625,0.00003543131799,0.00003560847014⟩
private def s584 : Side := ⟨0.091591883299875,0.0916085244728125,0.00009076683603,0.00009090495172⟩
private def s585 : Side := ⟨0.23420983434725,0.2342264755201875,0.00003543625934,0.00003561362352⟩
private def s586 : Side := ⟨0.09162516564575,0.091658447991625,0.00018156442043,0.00018161421181⟩
private def s587 : Side := ⟨0.2341432696555,0.234176552001375,0.00007102468886,0.00007111042445⟩
private def s588 : Side := ⟨0.09162516564575,0.0916418068186875,0.00009073385519,0.00009087194726⟩
private def s589 : Side := ⟨0.234176552001375,0.2341931931743125,0.00003544135234,0.00003561862813⟩
private def s590 : Side := ⟨0.091658447991625,0.0916750891645625,0.00009070086608,0.00009083899898⟩
private def s591 : Side := ⟨0.2341432696555,0.2341599108284375,0.00003544643902,0.00003562364193⟩
private def s592 : Side := ⟨0.0916917303375,0.091824859721,0.00072560171193,0.00072526882382⟩
private def s593 : Side := ⟨0.0916917303375,0.09175829502925,0.00036287513613,0.00036282325888⟩
private def s594 : Side := ⟨0.234010140272,0.23407670496375,0.00014219032656,0.00014222139064⟩
private def s595 : Side := ⟨0.0916917303375,0.091725012683375,0.00018143260171,0.00018148242456⟩
private def s596 : Side := ⟨0.23407670496375,0.234109987309625,0.00007104496368,0.00007113056591⟩
private def s597 : Side := ⟨0.0916917303375,0.0917083715104375,0.00009066793572,0.00009080603982⟩
private def s598 : Side := ⟨0.234109987309625,0.2341266284825625,0.00003545150214,0.00003562868216⟩
private def s599 : Side := ⟨0.091725012683375,0.0917416538563125,0.00009063502056,0.00009077311327⟩
private def s600 : Side := ⟨0.23407670496375,0.2340933461366875,0.0000354565245,0.00003563376602⟩
private def s601 : Side := ⟨0.09175829502925,0.091791577375125,0.00018130095013,0.00018135085255⟩
private def s602 : Side := ⟨0.234010140272,0.234043422617875,0.0000710651701,0.00007115079875⟩
private def s603 : Side := ⟨0.09175829502925,0.0917749362021875,0.00009060213171,0.00009074020817⟩
private def s604 : Side := ⟨0.234043422617875,0.2340600637908125,0.00003546162951,0.00003563877011⟩
private def s605 : Side := ⟨0.091791577375125,0.0918082185480625,0.00009056922471,0.00009070736892⟩
private def s606 : Side := ⟨0.234010140272,0.2340267814449375,0.00003546665928,0.00003564385231⟩
private def s607 : Side := ⟨0.091824859721,0.0919579891045,0.00072455021435,0.00072421834541⟩
private def s608 : Side := ⟨0.091824859721,0.09189142441275,0.00036234912535,0.00036229751979⟩
private def s609 : Side := ⟨0.2338770108885,0.23394357558025,0.000142271275,0.00014230231433⟩
private def s610 : Side := ⟨0.091824859721,0.091858142066875,0.00018116952441,0.00018121943625⟩
private def s611 : Side := ⟨0.23394357558025,0.233976857926125,0.00007108538114,0.00007117104998⟩
private def s612 : Side := ⟨0.091824859721,0.0918415008939375,0.00009053636501,0.00009067453003⟩
private def s613 : Side := ⟨0.233976857926125,0.2339934990990625,0.00003547173718,0.00003564888926⟩
private def s614 : Side := ⟨0.091858142066875,0.0918747832398125,0.00009050356252,0.00009064168154⟩
private def s615 : Side := ⟨0.23394357558025,0.2339602167531875,0.00003547670535,0.00003565403881⟩
private def s616 : Side := ⟨0.09189142441275,0.091924706758625,0.00018103826629,0.00018108823307⟩
private def s617 : Side := ⟨0.2338770108885,0.233910293234375,0.00007110566958,0.00007119124685⟩
private def s618 : Side := ⟨0.09189142441275,0.0919080655856875,0.00009047071629,0.00009060892433⟩
private def s619 : Side := ⟨0.233910293234375,0.2339269344073125,0.00003548182772,0.00003565903705⟩
private def s620 : Side := ⟨0.091924706758625,0.0919413479315625,0.00009043794582,0.00009057613887⟩
private def s621 : Side := ⟨0.2338770108885,0.2338936520614375,0.00003548694638,0.00003566404188⟩
private def s622 : Side := ⟨0.0919579891045,0.092091118488,0.00072350175671,0.0007231709088⟩
private def s623 : Side := ⟨0.0919579891045,0.09202455379625,0.00036182464214,0.00036177329731⟩
private def s624 : Side := ⟨0.233743881505,0.23381044619675,0.00014235234,0.00014238330583⟩
private def s625 : Side := ⟨0.0919579891045,0.091991271450375,0.00018090719364,0.00018095722432⟩
private def s626 : Side := ⟨0.23381044619675,0.233843728542625,0.00007112589718,0.0000712115276⟩
private def s627 : Side := ⟨0.0919579891045,0.0919746302774375,0.00009040520455,0.00009054337166⟩
private def s628 : Side := ⟨0.233843728542625,0.2338603697155625,0.00003549190354,0.00003566921108⟩
private def s629 : Side := ⟨0.091991271450375,0.0920079126233125,0.00009037244545,0.00009051066967⟩
private def s630 : Side := ⟨0.23381044619675,0.2338270873696875,0.00003549710349,0.00003567414039⟩
private def s631 : Side := ⟨0.09202455379625,0.092057836142125,0.00018077634544,0.00018082637021⟩
private def s632 : Side := ⟨0.233743881505,0.233777163850875,0.00007114613642,0.00007123181978⟩
private def s633 : Side := ⟨0.09202455379625,0.0920411949691875,0.00009033973161,0.00009047796977⟩
private def s634 : Side := ⟨0.233777163850875,0.2337938050238125,0.00003550210738,0.00003567926863⟩
private def s635 : Side := ⟨0.092057836142125,0.0920744773150625,0.00009030707049,0.00009044526445⟩
private def s636 : Side := ⟨0.233743881505,0.2337605226779375,0.00003550717892,0.00003568433211⟩
private def s637 : Side := ⟨0.092091118488,0.0922242478715,0.00072245633047,0.00072212649618⟩
private def s638 : Side := ⟨0.092091118488,0.09215768317975,0.00036130167642,0.00036125058832⟩
private def s639 : Side := ⟨0.2336107521215,0.23367731681325,0.00014243346848,0.00014246441852⟩
private def s640 : Side := ⟨0.092091118488,0.092124400833875,0.00018064564344,0.00018069574814⟩
private def s641 : Side := ⟨0.23367731681325,0.233710599159125,0.00007116645955,0.00007125205117⟩
private def s642 : Side := ⟨0.092091118488,0.0921077596609375,0.00009027435845,0.00009041265728⟩
private def s643 : Side := ⟨0.233710599159125,0.2337272403320625,0.00003551230077,0.00003568934817⟩
private def s644 : Side := ⟨0.092124400833875,0.0921410420068125,0.00009024176813,0.0000903799756⟩
private def s645 : Side := ⟨0.23367731681325,0.2336939579861875,0.00003551731515,0.00003569447458⟩
private def s646 : Side := ⟨0.09215768317975,0.092190965525625,0.00018051516883,0.00018056527613⟩
private def s647 : Side := ⟨0.2336107521215,0.233644034467375,0.00007118672796,0.00007127236038⟩
private def s648 : Side := ⟨0.09215768317975,0.0921743243526875,0.00009020913966,0.0000903473792⟩
private def s649 : Side := ⟨0.233644034467375,0.2336606756403125,0.00003552234521,0.0000356995882⟩
private def s650 : Side := ⟨0.092190965525625,0.0922076066985625,0.00009017653421,0.00009031480687⟩
private def s651 : Side := ⟨0.2336107521215,0.2336273932944375,0.000035527514,0.00003570456599⟩
private def s652 : Side := ⟨0.0922242478715,0.092357377255,0.00072141392578,0.0007210850912⟩
private def s653 : Side := ⟨0.0922242478715,0.09229081256325,0.00036078022339,0.0003607293845⟩
private def s654 : Side := ⟨0.233477622738,0.23354418742975,0.00014251467516,0.000142545638⟩
private def s655 : Side := ⟨0.0922242478715,0.092257530217375,0.00018038485783,0.00018043501712⟩
private def s656 : Side := ⟨0.23354418742975,0.233577469775625,0.00007120708378,0.00007129260532⟩
private def s657 : Side := ⟨0.0922242478715,0.0922408890444375,0.00009014395715,0.00009028225319⟩
private def s658 : Side := ⟨0.233577469775625,0.2335941109485625,0.00003553252336,0.00003570970609⟩
private def s659 : Side := ⟨0.092257530217375,0.0922741713903125,0.00009011141348,0.00009024971311⟩
private def s660 : Side := ⟨0.23354418742975,0.2335608286026875,0.00003553763673,0.00003571474508⟩
private def s661 : Side := ⟨0.09229081256325,0.092324094909125,0.00018025475095,0.0001803049298⟩
private def s662 : Side := ⟨0.233477622738,0.233510905083875,0.00007122738816,0.00007131292484⟩
private def s663 : Side := ⟨0.09229081256325,0.0923074537361875,0.0000900789078,0.00009021718198⟩
private def s664 : Side := ⟨0.233510905083875,0.2335275462568125,0.00003554269637,0.00003571984069⟩
private def s665 : Side := ⟨0.092324094909125,0.0923407360820625,0.00009004638881,0.00009018471104⟩
private def s666 : Side := ⟨0.233477622738,0.2334942639109375,0.00003554782525,0.00003572486996⟩
private def s667 : Side := ⟨0.092357377255,0.0924905066385,0.00072037451831,0.00072004669212⟩
private def s668 : Side := ⟨0.092357377255,0.09242394194675,0.00036026027053,0.00036020968532⟩
private def s669 : Side := ⟨0.2333444933545,0.23341105804625,0.00014259600726,0.00014262691738⟩
private def s670 : Side := ⟨0.092357377255,0.092390659600875,0.00018012479898,0.00018017506255⟩
private def s671 : Side := ⟨0.23341105804625,0.233444340392125,0.0000712477127,0.00007133324737⟩
private def s672 : Side := ⟨0.092357377255,0.0923740184279375,0.00009001391575,0.00009015224101⟩
private def s673 : Side := ⟨0.233444340392125,0.2334609815650625,0.00003555286568,0.00003572999057⟩
private def s674 : Side := ⟨0.092390659600875,0.0924073007738125,0.00008998143649,0.00009011982396⟩
private def s675 : Side := ⟨0.23341105804625,0.2334276992191875,0.00003555794059,0.0000357350796⟩
private def s676 : Side := ⟨0.09242394194675,0.092457224292625,0.00017999505723,0.00018004535927⟩
private def s677 : Side := ⟨0.2333444933545,0.233377775700375,0.00007126805861,0.00007135357172⟩
private def s678 : Side := ⟨0.09242394194675,0.0924405831196875,0.00008994900951,0.00009008740137⟩
private def s679 : Side := ⟨0.233377775700375,0.2333944168733125,0.00003556303259,0.00003574015444⟩
private def s680 : Side := ⟨0.092457224292625,0.0924738654655625,0.0000899166374,0.0000900549706⟩
private def s681 : Side := ⟨0.2333444933545,0.2333611345274375,0.00003556812427,0.0000357452325⟩
private def s682 : Side := ⟨0.0924905066385,0.092623636022,0.00071933810466,0.00071901127645⟩
private def s683 : Side := ⟨0.0924905066385,0.09255707133025,0.00035974181212,0.00035969148353⟩
private def s684 : Side := ⟨0.233211363971,0.23327792866275,0.00014267740421,0.00014270831753⟩
private def s685 : Side := ⟨0.0924905066385,0.092523788984375,0.00017986551905,0.0001799158258⟩
private def s686 : Side := ⟨0.23327792866275,0.233311211008625,0.00007128835684,0.00007137396695⟩
private def s687 : Side := ⟨0.0924905066385,0.0925071478114375,0.00008988421117,0.00009002264057⟩
private def s688 : Side := ⟨0.233311211008625,0.2333278521815625,0.00003557319823,0.00003575033118⟩
private def s689 : Side := ⟨0.092523788984375,0.0925404301573125,0.00008985184373,0.00008999029834⟩
private def s690 : Side := ⟨0.23327792866275,0.2332945698356875,0.00003557837727,0.00003575532769⟩
private def s691 : Side := ⟨0.09255707133025,0.092590353676125,0.00017973614351,0.00017978650225⟩
private def s692 : Side := ⟨0.233211363971,0.233244646316875,0.00007130874853,0.00007139429196⟩
private def s693 : Side := ⟨0.09255707133025,0.0925737125031875,0.00008981953646,0.00008995794248⟩
private def s694 : Side := ⟨0.233244646316875,0.2332612874898125,0.00003558336358,0.00003576051982⟩
private def s695 : Side := ⟨0.092590353676125,0.0926069948490625,0.0000897872347,0.00008992562759⟩
private def s696 : Side := ⟨0.233211363971,0.2332280051439375,0.00003558856027,0.00003576550449⟩
private def s697 : Side := ⟨0.092623636022,0.0927567654055,0.00071830466846,0.0007179788348⟩
private def s698 : Side := ⟨0.092623636022,0.09269020071375,0.00035922483618,0.00035917477821⟩
private def s699 : Side := ⟨0.2330782345875,0.23314479927925,0.00014275890813,0.00014278979666⟩
private def s700 : Side := ⟨0.092623636022,0.092656918367875,0.00017960696664,0.0001796573518⟩
private def s701 : Side := ⟨0.23314479927925,0.233178081625125,0.00007132909424,0.00007141468619⟩
private def s702 : Side := ⟨0.092623636022,0.0926402771949375,0.00008975493899,0.00008989335308⟩
private def s703 : Side := ⟨0.233178081625125,0.2331947227980625,0.00003559366957,0.00003577057945⟩
private def s704 : Side := ⟨0.092656918367875,0.0926735595408125,0.00008972264947,0.00008986111876⟩
private def s705 : Side := ⟨0.23314479927925,0.2331614404521875,0.00003559867406,0.00003577576212⟩
private def s706 : Side := ⟨0.09269020071375,0.092723483059625,0.00017947796242,0.00017952839966⟩
private def s707 : Side := ⟨0.2330782345875,0.233111516933375,0.00007134953467,0.00007143500898⟩
private def s708 : Side := ⟨0.09269020071375,0.0927068418866875,0.00008969042158,0.00008982886915⟩
private def s709 : Side := ⟨0.233111516933375,0.2331281581063125,0.00003560383655,0.00003578078971⟩
private def s710 : Side := ⟨0.092723483059625,0.0927401242325625,0.00008965819897,0.00008979666054⟩
private def s711 : Side := ⟨0.2330782345875,0.2330948757604375,0.00003560885935,0.00003578595989⟩
private def s712 : Side := ⟨0.0927567654055,0.092889894789,0.00071727420194,0.00071694934934⟩
private def s713 : Side := ⟨0.0927567654055,0.09282333009725,0.00035870935302,0.00035865954624⟩
private def s714 : Side := ⟨0.232945105204,0.23301166989575,0.00014284052348,0.00014287135063⟩
private def s715 : Side := ⟨0.0927567654055,0.092790047751375,0.00017934915413,0.00017939962176⟩
private def s716 : Side := ⟨0.23301166989575,0.233044952241625,0.00007136993017,0.00007145539998⟩
private def s717 : Side := ⟨0.0927567654055,0.0927734065784375,0.00008962598059,0.00008976449393⟩
private def s718 : Side := ⟨0.233044952241625,0.2330615934145625,0.00003561400518,0.00003579100996⟩
private def s719 : Side := ⟨0.092790047751375,0.0928066889243125,0.00008959382074,0.00008973231498⟩
private def s720 : Side := ⟨0.23301166989575,0.2330283110686875,0.00003561911649,0.00003579609746⟩
private def s721 : Side := ⟨0.09282333009725,0.092856612443125,0.00017922053081,0.00017927102826⟩
private def s722 : Side := ⟨0.232945105204,0.232978387549875,0.00007139035104,0.00007147578892⟩
private def s723 : Side := ⟨0.09282333009725,0.0928399712701875,0.00008956166181,0.00008970018124⟩
private def s724 : Side := ⟨0.232978387549875,0.2329950287228125,0.00003562417581,0.00003580123986⟩
private def s725 : Side := ⟨0.092856612443125,0.0928732536160625,0.00008952955736,0.00008966803911⟩
private def s726 : Side := ⟨0.232945105204,0.2329617463769375,0.00003562930567,0.00003580631464⟩
private def s727 : Side := ⟨0.092889894789,0.0930230241725,0.00071624667878,0.00071592282091⟩
private def s728 : Side := ⟨0.092889894789,0.09295645948075,0.00035819534029,0.00035814579721⟩
private def s729 : Side := ⟨0.2328119758205,0.23287854051225,0.0001429222172,0.00014295301281⟩
private def s730 : Side := ⟨0.092889894789,0.092923177134875,0.00017909207511,0.00017914263571⟩
private def s731 : Side := ⟨0.23287854051225,0.232911822858125,0.00007141072741,0.00007149624568⟩
private def s732 : Side := ⟨0.092889894789,0.0929065359619375,0.00008949744895,0.00008963594697⟩
private def s733 : Side := ⟨0.232911822858125,0.2329284640310625,0.00003563448856,0.00003581133931⟩
private def s734 : Side := ⟨0.092923177134875,0.0929398183078125,0.0000894653335,0.00008960390785⟩
private def s735 : Side := ⟨0.23287854051225,0.2328951816851875,0.000035639567,0.00003581647134⟩
private def s736 : Side := ⟨0.09295645948075,0.092989741826625,0.00017896381916,0.0001790144112⟩
private def s737 : Side := ⟨0.2328119758205,0.232845258166375,0.0000714311992,0.00007151663038⟩
private def s738 : Side := ⟨0.09295645948075,0.0929731006536875,0.00008943326343,0.00008957186929⟩
private def s739 : Side := ⟨0.232845258166375,0.2328618993393125,0.00003564466347,0.00003582158826⟩
private def s740 : Side := ⟨0.092989741826625,0.0930063829995625,0.00008940123493,0.00008953983505⟩
private def s741 : Side := ⟨0.2328119758205,0.2328286169934375,0.00003564976045,0.00003582670759⟩
private def s742 : Side := ⟨0.0930230241725,0.093156153556,0.00071522210368,0.00071489921952⟩
private def s743 : Side := ⟨0.0930230241725,0.09308958886425,0.00035768281343,0.00035763350302⟩
private def s744 : Side := ⟨0.232678846437,0.23274541112875,0.00014300398869,0.00014303478412⟩
private def s745 : Side := ⟨0.0930230241725,0.093056306518375,0.00017883573291,0.00017888638398⟩
private def s746 : Side := ⟨0.23274541112875,0.232778693474625,0.00007145162625,0.00007153708318⟩
private def s747 : Side := ⟨0.0930230241725,0.0930396653454375,0.00008936924379,0.00008950780929⟩
private def s748 : Side := ⟨0.232778693474625,0.2327953346475625,0.0000356548404,0.00003583184687⟩
private def s749 : Side := ⟨0.093056306518375,0.0930729476913125,0.00008933722947,0.00008947585249⟩
private def s750 : Side := ⟨0.23274541112875,0.2327620523016875,0.0000356600257,0.00003583688373⟩
private def s751 : Side := ⟨0.09308958886425,0.093122871210125,0.00017870786389,0.00017875850575⟩
private def s752 : Side := ⟨0.232678846437,0.232712128782875,0.00007147207816,0.00007155753451⟩
private def s753 : Side := ⟨0.09308958886425,0.0931062300371875,0.00008930529881,0.00008944385778⟩
private def s754 : Side := ⟨0.232712128782875,0.2327287699558125,0.0000356651589,0.00003584197561⟩
private def s755 : Side := ⟨0.093122871210125,0.0931395123830625,0.00008927333452,0.00008941194238⟩
private def s756 : Side := ⟨0.232678846437,0.2326954876099375,0.00003567022248,0.00003584714003⟩
private def s757 : Side := ⟨0.093156153556,0.0932892829395,0.00071420045027,0.00071387854635⟩
private def s758 : Side := ⟨0.093156153556,0.09322271824775,0.00035717174258,0.00035712268091⟩
private def s759 : Side := ⟨0.2325457170535,0.23261228174525,0.00014308586975,0.00014311663309⟩
private def s760 : Side := ⟨0.093156153556,0.093189435901875,0.00017858014143,0.00017863084637⟩
private def s761 : Side := ⟨0.23261228174525,0.232645564091125,0.00007149255439,0.00007157798493⟩
private def s762 : Side := ⟨0.093156153556,0.0931727947289375,0.00008924138672,0.00008938005613⟩
private def s763 : Side := ⟨0.232645564091125,0.2326622052640625,0.00003567533874,0.0000358522547⟩
private def s764 : Side := ⟨0.093189435901875,0.0932060770748125,0.00008920950522,0.00008934814918⟩
private def s765 : Side := ⟨0.23261228174525,0.2326289229181875,0.0000356804901,0.0000358573372⟩
private def s766 : Side := ⟨0.09322271824775,0.093256000593625,0.00017845260048,0.00017850337012⟩
private def s767 : Side := ⟨0.2325457170535,0.232578999399375,0.00007151305425,0.00007159843515⟩
private def s768 : Side := ⟨0.09322271824775,0.0932393594206875,0.00008917762744,0.00008931628405⟩
private def s769 : Side := ⟨0.232578999399375,0.2325956405723125,0.00003568565897,0.00003586240512⟩
private def s770 : Side := ⟨0.093256000593625,0.0932726417665625,0.00008914574638,0.00008928446769⟩
private def s771 : Side := ⟨0.2325457170535,0.2325623582264375,0.00003569068803,0.00003586761577⟩
private def s772 : Side := ⟨0.0932892829395,0.093422412323,0.00071318171772,0.00071286077722⟩
private def s773 : Side := ⟨0.0932892829395,0.09335584763125,0.0003566621232,0.00035661332289⟩
private def s774 : Side := ⟨0.23241258767,0.23247915236175,0.00014316781967,0.00014319860074⟩
private def s775 : Side := ⟨0.0932892829395,0.093322565285375,0.00017832526983,0.00017837604744⟩
private def s776 : Side := ⟨0.23247915236175,0.232512434707625,0.00007153350701,0.00007161895591⟩
private def s777 : Side := ⟨0.0932892829395,0.0933059241124375,0.00008911396676,0.00008925259535⟩
private def s778 : Side := ⟨0.232512434707625,0.2325290758805625,0.00003569583922,0.00003587270723⟩
private def s779 : Side := ⟨0.093322565285375,0.0933392064583125,0.00008908211263,0.0000892208429⟩
private def s780 : Side := ⟨0.23247915236175,0.2324957935346875,0.00003570095518,0.00003587783685⟩
private def s781 : Side := ⟨0.09335584763125,0.093389129977125,0.00017819808792,0.00017824893909⟩
private def s782 : Side := ⟨0.23241258767,0.232445870015875,0.0000715540514,0.00007163940852⟩
private def s783 : Side := ⟨0.09335584763125,0.0933724888041875,0.00008905034405,0.00008918905026⟩
private def s784 : Side := ⟨0.232445870015875,0.2324625111888125,0.00003570615803,0.00003588288252⟩
private def s785 : Side := ⟨0.093389129977125,0.0934057711500625,0.00008901859642,0.00008915728197⟩
private def s786 : Side := ⟨0.23241258767,0.2324292288429375,0.00003571129045,0.00003588800155⟩
private def s787 : Side := ⟨0.093422412323,0.0935555417065,0.00071216588247,0.00071184591079⟩
private def s788 : Side := ⟨0.093422412323,0.09348897701475,0.00035615396281,0.00035610540899⟩
private def s789 : Side := ⟨0.2322794582865,0.23234602297825,0.00014324990001,0.00014328062585⟩
private def s790 : Side := ⟨0.093422412323,0.093455694668875,0.00017807112721,0.00017812197186⟩
private def s791 : Side := ⟨0.23234602297825,0.232379305324125,0.00007157454654,0.00007165993386⟩
private def s792 : Side := ⟨0.093422412323,0.0934390534959375,0.00008898686077,0.00008912554695⟩
private def s793 : Side := ⟨0.232379305324125,0.2323959464970625,0.00003571633487,0.00003589321151⟩
private def s794 : Side := ⟨0.093455694668875,0.0934723358418125,0.00008895512777,0.00008909385448⟩
private def s795 : Side := ⟨0.23234602297825,0.2323626641511875,0.00003572155297,0.00003589825074⟩
private def s796 : Side := ⟨0.09348897701475,0.093522259360625,0.00017794431363,0.00017799521902⟩
private def s797 : Side := ⟨0.2322794582865,0.232312740632375,0.00007159506095,0.00007168046344⟩
private def s798 : Side := ⟨0.09348897701475,0.0935056181876875,0.00008892344385,0.00008906215809⟩
private def s799 : Side := ⟨0.232312740632375,0.2323293818053125,0.00003572664783,0.00003590341614⟩
private def s800 : Side := ⟨0.093522259360625,0.0935389005335625,0.00008889174272,0.00008903052401⟩
private def s801 : Side := ⟨0.2322794582865,0.2322960994594375,0.00003573174145,0.00003590858572⟩
private def s802 : Side := ⟨0.0935555417065,0.09368867109,0.00071115293396,0.00071083393288⟩
private def s803 : Side := ⟨0.0935555417065,0.09362210639825,0.0003556472397,0.00035559894852⟩
private def s804 : Side := ⟨0.232146328903,0.23221289359475,0.00014333206492,0.00014336275458⟩
private def s805 : Side := ⟨0.0935555417065,0.093588824052375,0.00017781770734,0.00017786861966⟩
private def s806 : Side := ⟨0.23221289359475,0.232246175940625,0.00007161559313,0.00007170099878⟩
private def s807 : Side := ⟨0.0935555417065,0.0935721828794375,0.0000888601263,0.00008899885029⟩
private def s808 : Side := ⟨0.232246175940625,0.2322628171135625,0.00003573695578,0.00003591363754⟩
private def s809 : Side := ⟨0.093588824052375,0.0936054652253125,0.00008882847125,0.0000889672602⟩
private def s810 : Side := ⟨0.23221289359475,0.2322295347676875,0.00003574199399,0.00003591886841⟩
private def s811 : Side := ⟨0.09362210639825,0.093655388744125,0.00017769124992,0.00017774223141⟩
private def s812 : Side := ⟨0.232146328903,0.232179611248875,0.00007163614141,0.00007172154157⟩
private def s813 : Side := ⟨0.09362210639825,0.0936387475711875,0.00008879687878,0.0000889356525⟩
private def s814 : Side := ⟨0.232179611248875,0.2321962524218125,0.00003574725712,0.00003592387732⟩
private def s815 : Side := ⟨0.093655388744125,0.0936720299170625,0.00008876528095,0.00008890409507⟩
private def s816 : Side := ⟨0.232146328903,0.2321629700759375,0.00003575230887,0.00003592910054⟩
private def s817 : Side := ⟨0.09368867109,0.0938218004735,0.00071014286836,0.00070982482273⟩
private def s818 : Side := ⟨0.09368867109,0.09375523578175,0.00035514197378,0.00035509390927⟩
private def s819 : Side := ⟨0.2320131995195,0.23207976421125,0.00014341430095,0.0001434450007⟩
private def s820 : Side := ⟨0.09368867109,0.093721953435875,0.00017756498927,0.00017761600562⟩
private def s821 : Side := ⟨0.23207976421125,0.232113046557125,0.000071656704,0.00007174209362⟩
private def s822 : Side := ⟨0.09368867109,0.0937053122629375,0.00008873372201,0.00008887254362⟩
private def s823 : Side := ⟨0.232113046557125,0.2321296877300625,0.00003575741063,0.0000359342767⟩
private def s824 : Side := ⟨0.093721953435875,0.0937385946088125,0.00008870218951,0.00008884101055⟩
private def s825 : Side := ⟨0.23207976421125,0.2320964053841875,0.00003576268418,0.00003593928403⟩
private def s826 : Side := ⟨0.09375523578175,0.093788518127625,0.00017743891095,0.00017748995596⟩
private def s827 : Side := ⟨0.2320131995195,0.232046481865375,0.00007167727889,0.00007176265696⟩
private def s828 : Side := ⟨0.09375523578175,0.0937718769546875,0.00008867067063,0.00008880950863⟩
private def s829 : Side := ⟨0.232046481865375,0.2320631230383125,0.00003576783286,0.00003594441917⟩
private def s830 : Side := ⟨0.093788518127625,0.0938051593005625,0.00008863915216,0.00008877805102⟩
private def s831 : Side := ⟨0.2320131995195,0.2320298406924375,0.00003577297846,0.00003594956034⟩
private def s832 : Side := ⟨0.0938218004735,0.093954929857,0.00070913566115,0.00070881858038⟩
private def s833 : Side := ⟨0.0938218004735,0.09388836516525,0.00035463812888,0.00035459031514⟩
private def s834 : Side := ⟨0.231880070136,0.23194663482775,0.00014349666179,0.00014352731086⟩
private def s835 : Side := ⟨0.0938218004735,0.093855082819375,0.00017731299433,0.00017736410229⟩
private def s836 : Side := ⟨0.23194663482775,0.231979917173625,0.00007169786396,0.00007178323373⟩
private def s837 : Side := ⟨0.0938218004735,0.0938384416464375,0.00008860767684,0.00008874659494⟩
private def s838 : Side := ⟨0.231979917173625,0.2319965583465625,0.00003577810328,0.00003595472524⟩
private def s839 : Side := ⟨0.093855082819375,0.0938717239923125,0.00008857623071,0.0000887151543⟩
private def s840 : Side := ⟨0.23194663482775,0.2319632760006875,0.00003578318962,0.00003595993157⟩
private def s841 : Side := ⟨0.09388836516525,0.093921647511125,0.00017718726909,0.00017723841418⟩
private def s842 : Side := ⟨0.231880070136,0.231913352481875,0.00007171845691,0.00007180382625⟩
private def s843 : Side := ⟨0.09388836516525,0.0939050063381875,0.00008854479941,0.00008868374341⟩
private def s844 : Side := ⟨0.231913352481875,0.2319299936548125,0.00003578835914,0.00003596505768⟩
private def s845 : Side := ⟨0.093921647511125,0.0939382886840625,0.00008851342462,0.00008865232055⟩
private def s846 : Side := ⟨0.231880070136,0.2318967113089375,0.00003579345475,0.00003597026065⟩
private def s847 : Side := ⟨0.093954929857,0.0940880592405,0.00070813130999,0.00070781518386⟩
private def s848 : Side := ⟨0.093954929857,0.09402149454875,0.00035413571193,0.00035408814703⟩
private def s849 : Side := ⟨0.2317469407525,0.23181350544425,0.00014357909392,0.00014360973889⟩
private def s850 : Side := ⟨0.093954929857,0.093988212202875,0.00017706173064,0.00017711289546⟩
private def s851 : Side := ⟨0.23181350544425,0.231846787790125,0.00007173905527,0.00007182443701⟩
private def s852 : Side := ⟨0.093954929857,0.0939715710299375,0.00008848203476,0.00008862095724⟩
private def s853 : Side := ⟨0.231846787790125,0.2318634289630625,0.00003579873739,0.00003597527956⟩
private def s854 : Side := ⟨0.093988212202875,0.0940048533758125,0.00008845067076,0.00008858961251⟩
private def s855 : Side := ⟨0.23181350544425,0.2318301466171875,0.00003580377132,0.00003598055012⟩
private def s856 : Side := ⟨0.09402149454875,0.094054776894625,0.00017693636835,0.000176987556⟩
private def s857 : Side := ⟨0.2317469407525,0.231780223098375,0.00007175972607,0.00007184499901⟩
private def s858 : Side := ⟨0.09402149454875,0.0940381357216875,0.00008841931671,0.00008855830222⟩
private def s859 : Side := ⟨0.231780223098375,0.2317968642713125,0.00003580895678,0.00003598567212⟩
private def s860 : Side := ⟨0.094054776894625,0.0940714180675625,0.00008838801283,0.00008852698611⟩
private def s861 : Side := ⟨0.2317469407525,0.2317635819254375,0.00003581413666,0.00003599080266⟩
private def s862 : Side := ⟨0.0940880592405,0.094221188624,0.00070712980028,0.00070681462358⟩
private def s863 : Side := ⟨0.0940880592405,0.09415462393225,0.00035363471735,0.00035358739841⟩
private def s864 : Side := ⟨0.231613811369,0.23168037606075,0.00014366164575,0.00014369223672⟩
private def s865 : Side := ⟨0.0940880592405,0.094121341586375,0.00017681116546,0.0001768624118⟩
private def s866 : Side := ⟨0.23168037606075,0.231713658406625,0.00007178032723,0.00007186565433⟩
private def s867 : Side := ⟨0.0940880592405,0.0941047004134375,0.00008835674247,0.00008849568078⟩
private def s868 : Side := ⟨0.231713658406625,0.2317302995795625,0.00003581929322,0.00003599595948⟩
private def s869 : Side := ⟨0.094121341586375,0.0941379827593125,0.00008832543202,0.00008846445978⟩
private def s870 : Side := ⟨0.23168037606075,0.2316970172336875,0.00003582440868,0.00003600116036⟩
private def s871 : Side := ⟨0.09415462393225,0.094187906278125,0.00017668615577,0.00017673742832⟩
private def s872 : Side := ⟨0.231613811369,0.231647093714875,0.00007180099508,0.00007188626668⟩
private def s873 : Side := ⟨0.09415462393225,0.0941712651051875,0.00008829423374,0.00008843317083⟩
private def s874 : Side := ⟨0.231647093714875,0.2316637348878125,0.0000358296045,0.00003600628385⟩
private def s875 : Side := ⟨0.094187906278125,0.0942045474510625,0.00008826296008,0.0000884020014⟩
private def s876 : Side := ⟨0.231613811369,0.2316304525419375,0.00003583486287,0.00003601134776⟩
private def s877 : Side := ⟨0.094221188624,0.0943543180075,0.00070613111984,0.00070581688767⟩
private def s878 : Side := ⟨0.094221188624,0.09428775331575,0.00035313514186,0.00035308806052⟩
private def s879 : Side := ⟨0.2314806819855,0.23154724667725,0.00014374425864,0.0001437748633⟩
private def s880 : Side := ⟨0.094221188624,0.094254470969875,0.00017656131051,0.00017661263357⟩
private def s881 : Side := ⟨0.23154724667725,0.231580529023125,0.00007182165686,0.00007190690883⟩
private def s882 : Side := ⟨0.094221188624,0.0942378297969375,0.00008823176262,0.00008837079989⟩
private def s883 : Side := ⟨0.231580529023125,0.2315971701960625,0.00003584002678,0.00003601650909⟩
private def s884 : Side := ⟨0.094254470969875,0.0942711121428125,0.00008820056618,0.00008833964142⟩
private def s885 : Side := ⟨0.23154724667725,0.2315638878501875,0.00003584507849,0.00003602178558⟩
private def s886 : Side := ⟨0.09428775331575,0.094321035661625,0.00017643665149,0.000176488005⟩
private def s887 : Side := ⟨0.2314806819855,0.231513964331375,0.00007184230933,0.00007192758404⟩
private def s888 : Side := ⟨0.09428775331575,0.0943043944886875,0.00008816940844,0.00008830848827⟩
private def s889 : Side := ⟨0.231513964331375,0.2315306055043125,0.00003585027848,0.00003602691677⟩
private def s890 : Side := ⟨0.094321035661625,0.0943376768345625,0.00008813827008,0.00008827735971⟩
private def s891 : Side := ⟨0.2314806819855,0.2314973231584375,0.00003585546978,0.00003603205962⟩
private def s892 : Side := ⟨0.0943543180075,0.094487447391,0.00070513525967,0.00070482196122⟩
private def s893 : Side := ⟨0.0943543180075,0.09442088269925,0.00035263697095,0.00035259013589⟩
private def s894 : Side := ⟨0.231347552602,0.23141411729375,0.0001438270105,0.00014385754107⟩
private def s895 : Side := ⟨0.0943543180075,0.094387600353375,0.00017631216626,0.00017636355431⟩
private def s896 : Side := ⟨0.23141411729375,0.231447399639625,0.0000718630186,0.00007194822623⟩
private def s897 : Side := ⟨0.0943543180075,0.0943709591804375,0.00008810718808,0.00008824621872⟩
private def s898 : Side := ⟨0.231447399639625,0.2314640408125625,0.00003586063456,0.00003603723196⟩
private def s899 : Side := ⟨0.094387600353375,0.0944042415263125,0.00008807608564,0.00008821514204⟩
private def s900 : Side := ⟨0.23141411729375,0.2314307584666875,0.000035865755,0.00003604245161⟩
private def s901 : Side := ⟨0.09442088269925,0.094454165045125,0.00017618786476,0.00017623927082⟩
private def s902 : Side := ⟨0.231347552602,0.231380834947875,0.00007188371152,0.00007196890856⟩
private def s903 : Side := ⟨0.09442088269925,0.0944375238721875,0.00008804499899,0.0000881840934⟩
private def s904 : Side := ⟨0.231380834947875,0.2313974761208125,0.00003587095233,0.00003604759735⟩
private def s905 : Side := ⟨0.094454165045125,0.0944708062180625,0.00008801396403,0.00008815303686⟩
private def s906 : Side := ⟨0.231347552602,0.2313641937749375,0.00003587620868,0.00003605268705⟩
private def s907 : Side := ⟨0.094487447391,0.0946205767745,0.00070414220043,0.00070382983978⟩
private def s908 : Side := ⟨0.094487447391,0.09455401208275,0.0003521402079,0.00035209360934⟩
private def s909 : Side := ⟨0.2312144232185,0.23128098791025,0.00014390980274,0.00014394036892⟩
private def s910 : Side := ⟨0.094487447391,0.094520729736875,0.00017606372257,0.0001761151782⟩
private def s911 : Side := ⟨0.23128098791025,0.231314270256125,0.00007190438435,0.00007198963479⟩
private def s912 : Side := ⟨0.094487447391,0.0945040885639375,0.00008798290277,0.00008812205035⟩
private def s913 : Side := ⟨0.231314270256125,0.2313309114290625,0.00003588136714,0.00003605787761⟩
private def s914 : Side := ⟨0.094520729736875,0.0945373709098125,0.00008795190715,0.0000880910419⟩
private def s915 : Side := ⟨0.23128098791025,0.2312976290831875,0.0000358865489,0.00003606304785⟩
private def s916 : Side := ⟨0.09455401208275,0.094587294428625,0.00017593976616,0.00017599124925⟩
private def s917 : Side := ⟨0.2312144232185,0.231247705564375,0.00007192510266,0.00007201033938⟩
private def s918 : Side := ⟨0.09455401208275,0.0945706532556875,0.00008792095523,0.0000880600334⟩
private def s919 : Side := ⟨0.231247705564375,0.2312643467373125,0.00003589173607,0.00003606821566⟩
private def s920 : Side := ⟨0.094587294428625,0.0946039356015625,0.00008788996781,0.00008802910399⟩
private def s921 : Side := ⟨0.2312144232185,0.2312310643914375,0.00003589691077,0.00003607339892⟩
private def s922 : Side := ⟨0.0946205767745,0.094753706158,0.00070315193436,0.00070284050747⟩
private def s923 : Side := ⟨0.0946205767745,0.09468714146625,0.00035164483194,0.00035159848979⟩
private def s924 : Side := ⟨0.231081293835,0.23114785852675,0.00014399274271,0.00014402323986⟩
private def s925 : Side := ⟨0.0946205767745,0.094653859120375,0.00017581595924,0.00017586751951⟩
private def s926 : Side := ⟨0.23114785852675,0.231181140872625,0.00007194586235,0.00007203102645⟩
private def s927 : Side := ⟨0.0946205767745,0.0946372179474375,0.00008785903583,0.0000879981627⟩
private def s928 : Side := ⟨0.231181140872625,0.2311977820455625,0.00003590205512,0.00003607861551⟩
private def s929 : Side := ⟨0.094653859120375,0.0946705002933125,0.0000878280793,0.00008796728946⟩
private def s930 : Side := ⟨0.23114785852675,0.2311644996996875,0.00003590729016,0.0000360837444⟩
private def s931 : Side := ⟨0.09468714146625,0.094720423812125,0.00017569234492,0.00017574394515⟩
private def s932 : Side := ⟨0.231081293835,0.231114576180875,0.00007196658968,0.00007205176975⟩
private def s933 : Side := ⟨0.09468714146625,0.0947037826391875,0.00008779718851,0.00008793639395⟩
private def s934 : Side := ⟨0.231114576180875,0.2311312173538125,0.00003591245905,0.00003608894242⟩
private def s935 : Side := ⟨0.094720423812125,0.0947370649850625,0.00008776633963,0.00008790549995⟩
private def s936 : Side := ⟨0.231081293835,0.2310979350079375,0.00003591768278,0.00003609408859⟩
private def s937 : Side := ⟨0.094753706158,0.0948868355415,0.00070216445182,0.00070185395042⟩
private def s938 : Side := ⟨0.094753706158,0.09482027084975,0.00035115085569,0.00035110475286⟩
private def s939 : Side := ⟨0.2309481644515,0.23101472914325,0.00014407576135,0.00014410622326⟩
private def s940 : Side := ⟨0.094753706158,0.094786988503875,0.00017556893206,0.00017562051658⟩
private def s941 : Side := ⟨0.23101472914325,0.231048011489125,0.00007198734971,0.00007207250425⟩
private def s942 : Side := ⟨0.094753706158,0.0947703473309375,0.00008773545147,0.00008787468859⟩
private def s943 : Side := ⟨0.231048011489125,0.2310646526620625,0.00003592280456,0.00003609933969⟩
private def s944 : Side := ⟨0.094786988503875,0.0948036296768125,0.0000877046133,0.00008784387057⟩
private def s945 : Side := ⟨0.23101472914325,0.2310313703161875,0.00003592808418,0.00003610443595⟩
private def s946 : Side := ⟨0.09482027084975,0.094853553195625,0.00017544563819,0.00017549731551⟩
private def s947 : Side := ⟨0.2309481644515,0.230981446797375,0.00007200806843,0.00007209330397⟩
private def s948 : Side := ⟨0.09482027084975,0.0948369120226875,0.00008767380014,0.00008781307082⟩
private def s949 : Side := ⟨0.230981446797375,0.2309980879703125,0.00003593322601,0.00003610967298⟩
private def s950 : Side := ⟨0.094853553195625,0.0948701943685625,0.00008764304363,0.00008778225766⟩
private def s951 : Side := ⟨0.2309481644515,0.2309648056244375,0.00003593835097,0.00003611492987⟩
private def s952 : Side := ⟨0.0948868355415,0.095019964925,0.00070117973475,0.0007008701633⟩
private def s953 : Side := ⟨0.0948868355415,0.09495340023325,0.00035065826901,0.00035061239698⟩
private def s954 : Side := ⟨0.230815035068,0.23088159975975,0.0001441588565,0.00014418932161⟩
private def s955 : Side := ⟨0.0948868355415,0.094920117887375,0.00017532254588,0.00017537425867⟩
private def s956 : Side := ⟨0.23088159975975,0.230914882105625,0.0000720288799,0.00007211403489⟩
private def s957 : Side := ⟨0.0948868355415,0.0949034767144375,0.00008761226105,0.00008775151375⟩
private def s958 : Side := ⟨0.230914882105625,0.2309315232785625,0.00003594357988,0.00003612008581⟩
private def s959 : Side := ⟨0.094920117887375,0.0949367590603125,0.00008758154032,0.00008772075114⟩
private def s960 : Side := ⟨0.23088159975975,0.2308982409326875,0.00003594875599,0.00003612529754⟩
private def s961 : Side := ⟨0.09495340023325,0.094986682579125,0.00017519964646,0.000175251354⟩
private def s962 : Side := ⟨0.230815035068,0.230848317413875,0.00007204964043,0.0000721348407⟩
private def s963 : Side := ⟨0.09495340023325,0.0949700414061875,0.00008755079793,0.00008769005328⟩
private def s964 : Side := ⟨0.230848317413875,0.2308649585868125,0.00003595400009,0.00003613044428⟩
private def s965 : Side := ⟨0.094986682579125,0.0950033237520625,0.00008752006406,0.00008765938995⟩
private def s966 : Side := ⟨0.230815035068,0.2308316762409375,0.00003595915548,0.00003613568272⟩
private def s967 : Side := ⟨0.095019964925,0.0951530943085,0.00070019777877,0.00069988912725⟩
private def s968 : Side := ⟨0.095019964925,0.09508652961675,0.00035016705378,0.00035012142862⟩
private def s969 : Side := ⟨0.2306819056845,0.23074847037625,0.00014424205801,0.0001442725054⟩
private def s970 : Side := ⟨0.095019964925,0.095053247270875,0.00017507689689,0.0001751286438⟩
private def s971 : Side := ⟨0.23074847037625,0.230781752722125,0.00007207048368,0.00007215558778⟩
private def s972 : Side := ⟨0.095019964925,0.0950366060979375,0.00008748942568,0.00008762867415⟩
private def s973 : Side := ⟨0.230781752722125,0.2307983938950625,0.0000359644816,0.00003614075344⟩
private def s974 : Side := ⟨0.095053247270875,0.0950698884438125,0.00008745874101,0.00008759804759⟩
private def s975 : Side := ⟨0.23074847037625,0.2307651115491875,0.00003596968304,0.00003614595183⟩
private def s976 : Side := ⟨0.09508652961675,0.095119811962625,0.00017495430534,0.00017500611918⟩
private def s977 : Side := ⟨0.2306819056845,0.230715188030375,0.0000720912657,0.00007217642008⟩
private def s978 : Side := ⟨0.09508652961675,0.0951031707896875,0.00008742809629,0.000087567424⟩
private def s979 : Side := ⟨0.230715188030375,0.2307318292033125,0.00003597488051,0.00003615115719⟩
private def s980 : Side := ⟨0.095119811962625,0.0951364531355625,0.00008739746321,0.00008753683164⟩
private def s981 : Side := ⟨0.2306819056845,0.2306985468574375,0.00003598005602,0.00003615638751⟩
private def s982 : Side := ⟨0.0951530943085,0.095286223692,0.00069921857242,0.00069891083061⟩
private def s983 : Side := ⟨0.0951530943085,0.09521965900025,0.00034967722746,0.00034963181876⟩
private def s984 : Side := ⟨0.230548776301,0.23061534099275,0.00014432535838,0.00014435578246⟩
private def s985 : Side := ⟨0.0951530943085,0.095186376654375,0.00017483190285,0.00017488374839⟩
private def s986 : Side := ⟨0.23061534099275,0.230648623338625,0.00007211211976,0.00007219720437⟩
private def s987 : Side := ⟨0.0951530943085,0.0951697354814375,0.00008736687023,0.00008750624201⟩
private def s988 : Side := ⟨0.230648623338625,0.2306652645115625,0.00003598519156,0.0000361616608⟩
private def s989 : Side := ⟨0.095186376654375,0.0952030178273125,0.00008733628827,0.00008747568414⟩
private def s990 : Side := ⟨0.23061534099275,0.2306319821656875,0.00003599040773,0.00003616685647⟩
private def s991 : Side := ⟨0.09521965900025,0.095252941346125,0.00017470968613,0.000174761534⟩
private def s992 : Side := ⟨0.230548776301,0.230582058646875,0.00007213290169,0.00007221808482⟩
private def s993 : Side := ⟨0.09521965900025,0.0952363001731875,0.0000873057451,0.00008744513022⟩
private def s994 : Side := ⟨0.230582058646875,0.2305986998198125,0.00003599568646,0.00003617199259⟩
private def s995 : Side := ⟨0.095252941346125,0.0952695825190625,0.00008727521092,0.00008741461⟩
private def s996 : Side := ⟨0.230548776301,0.2305654174739375,0.00003600087115,0.00003617722575⟩
private def s997 : Side := ⟨0.095286223692,0.0954193530755,0.00069824209776,0.00069793526832⟩
private def s998 : Side := ⟨0.095286223692,0.09535278838375,0.00034918875797,0.00034914358795⟩
private def s999 : Side := ⟨0.2304156469175,0.23048221160925,0.00014440874747,0.00014443916326⟩
private def s1000 : Side := ⟨0.095286223692,0.095319506037875,0.00017458761751,0.00017463951295⟩
private def s1001 : Side := ⟨0.23048221160925,0.230515493955125,0.00007215374433,0.00007223892863⟩
private def s1002 : Side := ⟨0.095286223692,0.0953028648649375,0.00008724471279,0.00008738409638⟩
private def s1003 : Side := ⟨0.230515493955125,0.2305321351280625,0.00003600608233,0.00003618243543⟩
private def s1004 : Side := ⟨0.095319506037875,0.0953361472108125,0.00008721422015,0.00008735361987⟩
private def s1005 : Side := ⟨0.23048221160925,0.2304988527821875,0.00003601130192,0.00003618763971⟩
private def s1006 : Side := ⟨0.09535278838375,0.095386070729625,0.0001744657108,0.00017451767072⟩
private def s1007 : Side := ⟨0.2304156469175,0.230448929263375,0.00007217464176,0.00007225974174⟩
private def s1008 : Side := ⟨0.09535278838375,0.0953694295566875,0.00008718375938,0.00008732315405⟩
private def s1009 : Side := ⟨0.230448929263375,0.2304655704363125,0.00003601651189,0.00003619285662⟩
private def s1010 : Side := ⟨0.095386070729625,0.0954027119025625,0.00008715329919,0.00008729273016⟩
private def s1011 : Side := ⟨0.2304156469175,0.2304322880904375,0.00003602169416,0.00003619810424⟩
private def s1012 : Side := ⟨0.0954193530755,0.095552482459,0.00069726834534,0.00069696242697⟩
private def s1013 : Side := ⟨0.0954193530755,0.09548591776725,0.00034870165011,0.00034865671995⟩
private def s1014 : Side := ⟨0.230282517534,0.23034908222575,0.00014449224709,0.00014452262633⟩
private def s1015 : Side := ⟨0.0954193530755,0.095452635421375,0.0001743440028,0.00017439596981⟩
private def s1016 : Side := ⟨0.23034908222575,0.230382364571625,0.00007219551865,0.00007228059949⟩
private def s1017 : Side := ⟨0.0954193530755,0.0954359942484375,0.00008712286524,0.0000872623225⟩
private def s1018 : Side := ⟨0.230382364571625,0.2303990057445625,0.00003602696913,0.00003620326218⟩
private def s1019 : Side := ⟨0.095452635421375,0.0954692765943125,0.00008709248287,0.00008723190569⟩
private def s1020 : Side := ⟨0.23034908222575,0.2303657233986875,0.00003603218024,0.00003620848699⟩
private def s1021 : Side := ⟨0.09548591776725,0.095519200113125,0.00017422243861,0.00017427446439⟩
private def s1022 : Side := ⟨0.230282517534,0.230315799879875,0.00007221636881,0.00007230150809⟩
private def s1023 : Side := ⟨0.09548591776725,0.0955025589401875,0.00008706206232,0.00008720156943⟩
private def s1024 : Side := ⟨0.230315799879875,0.2303324410528125,0.00003603744785,0.00003621365832⟩
private def s1025 : Side := ⟨0.095519200113125,0.0955358412860625,0.00008703174301,0.00008717117428⟩
private def s1026 : Side := ⟨0.230282517534,0.2302991587069375,0.00003604261545,0.00003621893267⟩
private def s1027 : Side := ⟨0.095552482459,0.0956856118425,0.0006962973077,0.00069599229129⟩
private def s1028 : Side := ⟨0.095552482459,0.09561904715075,0.00034821590334,0.00034817120392⟩
private def s1029 : Side := ⟨0.2301493881505,0.23021595284225,0.00014457584177,0.00014460618747⟩
private def s1030 : Side := ⟨0.095552482459,0.095585764804875,0.00017410107238,0.00017415309962⟩
private def s1031 : Side := ⟨0.23021595284225,0.230249235188125,0.00007223725506,0.00007232240475⟩
private def s1032 : Side := ⟨0.095552482459,0.0955691236319375,0.00008700137701,0.0000871408681⟩
private def s1033 : Side := ⟨0.230249235188125,0.2302658763610625,0.00003604780334,0.00003622418975⟩
private def s1034 : Side := ⟨0.095585764804875,0.0956024059778125,0.00008697104567,0.00008711056951⟩
private def s1035 : Side := ⟨0.23021595284225,0.2302325940151875,0.00003605313176,0.00003622930933⟩
private def s1036 : Side := ⟨0.09561904715075,0.095652329496625,0.00017397983778,0.0001740319411⟩
private def s1037 : Side := ⟨0.2301493881505,0.230182670496375,0.00007225817081,0.00007234329608⟩
private def s1038 : Side := ⟨0.09561904715075,0.0956356883236875,0.00008694077261,0.00008708025485⟩
private def s1039 : Side := ⟨0.230182670496375,0.2301993116693125,0.00003605830587,0.00003623458623⟩
private def s1040 : Side := ⟨0.095652329496625,0.0956689706695625,0.00008691046615,0.00008705001574⟩
private def s1041 : Side := ⟨0.2301493881505,0.2301660293234375,0.00003606358422,0.00003623976192⟩
private def s1042 : Side := ⟨0.0956856118425,0.095818741226,0.00069532896564,0.00069502485786⟩
private def s1043 : Side := ⟨0.0956856118425,0.09575217653425,0.000347731498,0.00034768704819⟩
private def s1044 : Side := ⟨0.230016258767,0.23008282345875,0.00014465951337,0.00014468986515⟩
private def s1045 : Side := ⟨0.0956856118425,0.095718894188375,0.00017385880642,0.00017391091654⟩
private def s1046 : Side := ⟨0.23008282345875,0.230116105804625,0.00007227910933,0.00007236418883⟩
private def s1047 : Side := ⟨0.0956856118425,0.0957022530154375,0.00008688020666,0.00008701977178⟩
private def s1048 : Side := ⟨0.230116105804625,0.2301327469775625,0.00003606881035,0.00003624499285⟩
private def s1049 : Side := ⟨0.095718894188375,0.0957355353613125,0.00008685001675,0.00008698950032⟩
private def s1050 : Side := ⟨0.23008282345875,0.2300994646316875,0.00003607396614,0.00003625029714⟩
private def s1051 : Side := ⟨0.09575217653425,0.095785458880125,0.00017373792936,0.00017379007416⟩
private def s1052 : Side := ⟨0.230016258767,0.230049541112875,0.00007230006372,0.00007238508992⟩
private def s1053 : Side := ⟨0.09575217653425,0.0957688177071875,0.0000868198036,0.00008695929412⟩
private def s1054 : Side := ⟨0.230049541112875,0.2300661822858125,0.00003607930997,0.00003625541643⟩
private def s1055 : Side := ⟨0.095785458880125,0.0958021000530625,0.00008678958905,0.0000869291313⟩
private def s1056 : Side := ⟨0.230016258767,0.2300328999399375,0.00003608454714,0.0000362606454⟩
private def s1057 : Side := ⟨0.095818741226,0.0959518706095,0.0006943633176,0.00069406010577⟩
private def s1058 : Side := ⟨0.095818741226,0.09588530591775,0.00034724845345,0.00034720422216⟩
private def s1059 : Side := ⟨0.2298831293835,0.22994969407525,0.00014474331021,0.0001447736114⟩
private def s1060 : Side := ⟨0.095818741226,0.095852023571875,0.00017361720953,0.00017366941033⟩
private def s1061 : Side := ⟨0.22994969407525,0.229982976421125,0.00007232102693,0.00007240600642⟩
private def s1062 : Side := ⟨0.095818741226,0.0958353823989375,0.00008675939463,0.00008689899029⟩
private def s1063 : Side := ⟨0.229982976421125,0.2299996175940625,0.00003608965952,0.00003626600218⟩
private def s1064 : Side := ⟨0.095852023571875,0.0958686647448125,0.00008672924154,0.00008686884985⟩
private def s1065 : Side := ⟨0.22994969407525,0.2299663352481875,0.00003609490538,0.00003627122852⟩
private def s1066 : Side := ⟨0.09588530591775,0.095918588263625,0.00017349667303,0.00017354889826⟩
private def s1067 : Side := ⟨0.2298831293835,0.229916411729375,0.00007234192264,0.00007242701466⟩
private def s1068 : Side := ⟨0.09588530591775,0.0959019470906875,0.00008669915065,0.00008683868907⟩
private def s1069 : Side := ⟨0.229916411729375,0.2299330529023125,0.00003610026648,0.00003627634266⟩
private def s1070 : Side := ⟨0.095918588263625,0.0959352294365625,0.00008666902725,0.0000868086026⟩
private def s1071 : Side := ⟨0.2298831293835,0.2298997705564375,0.00003610544827,0.00003628163913⟩
private def s1072 : Side := ⟨0.0959518706095,0.09601843530125,0.00034676674239,0.00034672274192⟩
private def s1073 : Side := ⟨0.22975,0.22981656469175,0.00014482720879,0.00014485745005⟩
private def s1074 : Side := ⟨0.0959518706095,0.095985152955375,0.00017337628279,0.00017342857431⟩
private def s1075 : Side := ⟨0.22981656469175,0.229849847037625,0.00007236295074,0.0000724479148⟩
private def s1076 : Side := ⟨0.0959518706095,0.0959685117824375,0.00008663894911,0.00008677851264⟩
private def s1077 : Side := ⟨0.229849847037625,0.2298664882105625,0.00003611070891,0.00003628685979⟩
private def s1078 : Side := ⟨0.095985152955375,0.0960017941283125,0.00008660887841,0.00008674845696⟩
private def s1079 : Side := ⟨0.22981656469175,0.2298332058646875,0.00003611589203,0.000036292161⟩
private def s1080 : Side := ⟨0.09601843530125,0.096051717647125,0.00017325608264,0.00017330839397⟩
private def s1081 : Side := ⟨0.22975,0.229783282345875,0.00007238389642,0.00007246892164⟩
private def s1082 : Side := ⟨0.09601843530125,0.0960350764741875,0.00008657883463,0.00008671841604⟩
private def s1083 : Side := ⟨0.229783282345875,0.2297999235188125,0.00003612125565,0.00003629728476⟩
private def s1084 : Side := ⟨0.096051717647125,0.0960683588200625,0.00008654877921,0.00008668842839⟩
private def s1085 : Side := ⟨0.22975,0.2297666411729375,0.00003612650531,0.00003630252551⟩

private def col0 : Grid :=
  (.cutY 0.234276399039
    (.cutY 0.2320131995195
    (.cutY 0.230815035068
    (.cutY 0.230282517534
    (.cutY 0.230016258767
    (.cutY 0.2298831293835 (.leaf s0 s1) (.leaf s0 s2))
    (.cutY 0.2301493881505 (.leaf s0 s3) (.leaf s0 s4)))
    (.cutY 0.230548776301
    (.cutY 0.2304156469175 (.leaf s0 s5) (.leaf s0 s6))
    (.cutY 0.2306819056845 (.leaf s0 s7) (.leaf s0 s8))))
    (.cutY 0.231347552602
    (.cutY 0.231081293835
    (.cutY 0.2309481644515 (.leaf s0 s9) (.leaf s0 s10))
    (.cutY 0.2312144232185 (.leaf s0 s11) (.leaf s0 s12)))
    (.cutY 0.231613811369
    (.cutY 0.2314806819855 (.leaf s0 s13) (.leaf s0 s14))
    (.cutY 0.2317469407525 (.leaf s0 s15)
    (.cutY 0.231880070136 (.leaf s0 s16) (.leaf s0 s17))))))
    (.cutY 0.2330782345875
    (.cutY 0.2325457170535
    (.cutY 0.2322794582865
    (.cutY 0.232146328903 (.leaf s0 s18) (.leaf s0 s19))
    (.cutY 0.23241258767 (.leaf s0 s20) (.leaf s0 s21)))
    (.cutY 0.2328119758205
    (.cutY 0.232678846437 (.leaf s0 s22) (.leaf s0 s23))
    (.cutY 0.232945105204 (.leaf s0 s24) (.leaf s0 s25))))
    (.cutY 0.2336107521215
    (.cutY 0.2333444933545
    (.cutY 0.233211363971 (.leaf s0 s26) (.leaf s0 s27))
    (.cutY 0.233477622738 (.leaf s0 s28) (.leaf s0 s29)))
    (.cutY 0.2338770108885
    (.cutY 0.233743881505 (.leaf s0 s30) (.leaf s0 s31))
    (.cutY 0.234010140272 (.leaf s0 s32)
    (.cutY 0.2341432696555 (.leaf s0 s33) (.leaf s0 s34)))))))
    (.cutY 0.2365395985585
    (.cutY 0.235341434107
    (.cutY 0.234808916573
    (.cutY 0.234542657806
    (.cutY 0.2344095284225 (.leaf s0 s35) (.leaf s0 s36))
    (.cutY 0.2346757871895 (.leaf s0 s37) (.leaf s0 s38)))
    (.cutY 0.23507517534
    (.cutY 0.2349420459565 (.leaf s0 s39) (.leaf s0 s40))
    (.cutY 0.2352083047235 (.leaf s0 s41) (.leaf s0 s42))))
    (.cutY 0.235873951641
    (.cutY 0.235607692874
    (.cutY 0.2354745634905 (.leaf s0 s43) (.leaf s0 s44))
    (.cutY 0.2357408222575 (.leaf s0 s45) (.leaf s0 s46)))
    (.cutY 0.236140210408
    (.cutY 0.2360070810245 (.leaf s0 s47) (.leaf s0 s48))
    (.cutY 0.2362733397915 (.leaf s0 s49)
    (.cutY 0.236406469175 (.leaf s0 s50) (.leaf s0 s51))))))
    (.cutY 0.2376046336265
    (.cutY 0.2370721160925
    (.cutY 0.2368058573255
    (.cutY 0.236672727942 (.leaf s0 s52) (.leaf s0 s53))
    (.cutY 0.236938986709 (.leaf s0 s54) (.leaf s0 s55)))
    (.cutY 0.2373383748595
    (.cutY 0.237205245476 (.leaf s0 s56) (.leaf s0 s57))
    (.cutY 0.237471504243 (.leaf s0 s58) (.leaf s0 s59))))
    (.cutY 0.2381371511605
    (.cutY 0.2378708923935
    (.cutY 0.23773776301 (.leaf s0 s60) (.leaf s0 s61))
    (.cutY 0.238004021777 (.leaf s0 s62) (.leaf s0 s63)))
    (.cutY 0.2384034099275
    (.cutY 0.238270280544 (.leaf s0 s64) (.leaf s0 s65))
    (.cutY 0.238536539311 (.leaf s0 s66)
    (.cutY 0.2386696686945 (.leaf s0 s67)
    (.cutX 0.08709876660675
    (.cutY 0.23873623338625 (.leaf s68 s69)
    (.cutX 0.087065484260875
    (.cutY 0.238769515732125 (.leaf s70 s71) (.leaf s72 s73)) (.leaf s74 s75)))
    (.cutX 0.087132048952625
    (.cutY 0.238702951040375 (.leaf s76 s77) (.leaf s78 s79)) (.leaf s80 s81))))))))))
private def col1 : Grid :=
  (.cutY 0.2341432696555
    (.cutY 0.231880070136
    (.cutY 0.230815035068
    (.cutY 0.230282517534
    (.cutY 0.230016258767
    (.cutY 0.2298831293835 (.leaf s82 s1) (.leaf s82 s2))
    (.cutY 0.2301493881505 (.leaf s82 s3) (.leaf s82 s4)))
    (.cutY 0.230548776301
    (.cutY 0.2304156469175 (.leaf s82 s5) (.leaf s82 s6))
    (.cutY 0.2306819056845 (.leaf s82 s7) (.leaf s82 s8))))
    (.cutY 0.231347552602
    (.cutY 0.231081293835
    (.cutY 0.2309481644515 (.leaf s82 s9) (.leaf s82 s10))
    (.cutY 0.2312144232185 (.leaf s82 s11) (.leaf s82 s12)))
    (.cutY 0.231613811369
    (.cutY 0.2314806819855 (.leaf s82 s13) (.leaf s82 s14))
    (.cutY 0.2317469407525 (.leaf s82 s15) (.leaf s82 s16)))))
    (.cutY 0.232945105204
    (.cutY 0.23241258767
    (.cutY 0.232146328903
    (.cutY 0.2320131995195 (.leaf s82 s17) (.leaf s82 s18))
    (.cutY 0.2322794582865 (.leaf s82 s19) (.leaf s82 s20)))
    (.cutY 0.232678846437
    (.cutY 0.2325457170535 (.leaf s82 s21) (.leaf s82 s22))
    (.cutY 0.2328119758205 (.leaf s82 s23) (.leaf s82 s24))))
    (.cutY 0.233477622738
    (.cutY 0.233211363971
    (.cutY 0.2330782345875 (.leaf s82 s25) (.leaf s82 s26))
    (.cutY 0.2333444933545 (.leaf s82 s27) (.leaf s82 s28)))
    (.cutY 0.233743881505
    (.cutY 0.2336107521215 (.leaf s82 s29) (.leaf s82 s30))
    (.cutY 0.2338770108885 (.leaf s82 s31)
    (.cutY 0.234010140272 (.leaf s82 s32) (.leaf s82 s33)))))))
    (.cutY 0.236406469175
    (.cutY 0.2352083047235
    (.cutY 0.2346757871895
    (.cutY 0.2344095284225
    (.cutY 0.234276399039 (.leaf s82 s34) (.leaf s82 s35))
    (.cutY 0.234542657806 (.leaf s82 s36) (.leaf s82 s37)))
    (.cutY 0.2349420459565
    (.cutY 0.234808916573 (.leaf s82 s38) (.leaf s82 s39))
    (.cutY 0.23507517534 (.leaf s82 s40) (.leaf s82 s41))))
    (.cutY 0.2357408222575
    (.cutY 0.2354745634905
    (.cutY 0.235341434107 (.leaf s82 s42) (.leaf s82 s43))
    (.cutY 0.235607692874 (.leaf s82 s44) (.leaf s82 s45)))
    (.cutY 0.2360070810245
    (.cutY 0.235873951641 (.leaf s82 s46) (.leaf s82 s47))
    (.cutY 0.236140210408 (.leaf s82 s48)
    (.cutY 0.2362733397915 (.leaf s82 s49) (.leaf s82 s50))))))
    (.cutY 0.237471504243
    (.cutY 0.236938986709
    (.cutY 0.236672727942
    (.cutY 0.2365395985585 (.leaf s82 s51) (.leaf s82 s52))
    (.cutY 0.2368058573255 (.leaf s82 s53) (.leaf s82 s54)))
    (.cutY 0.237205245476
    (.cutY 0.2370721160925 (.leaf s82 s55) (.leaf s82 s56))
    (.cutY 0.2373383748595 (.leaf s82 s57) (.leaf s82 s58))))
    (.cutY 0.238004021777
    (.cutY 0.23773776301
    (.cutY 0.2376046336265 (.leaf s82 s59) (.leaf s82 s60))
    (.cutY 0.2378708923935 (.leaf s82 s61) (.leaf s82 s62)))
    (.cutY 0.238270280544
    (.cutY 0.2381371511605 (.leaf s82 s63) (.leaf s82 s64))
    (.cutY 0.2384034099275 (.leaf s82 s65)
    (.cutY 0.238536539311 (.leaf s82 s66)
    (.cutX 0.08723189599025
    (.cutY 0.23860310400275 (.leaf s83 s84)
    (.cutX 0.087198613644375
    (.cutY 0.238636386348625 (.leaf s85 s86) (.leaf s87 s88)) (.leaf s89 s90)))
    (.cutX 0.087265178336125
    (.cutY 0.238569821656875 (.leaf s91 s92) (.leaf s93 s94)) (.leaf s95 s96))))))))))
private def col2 : Grid :=
  (.cutY 0.2341432696555
    (.cutY 0.231880070136
    (.cutY 0.230815035068
    (.cutY 0.230282517534
    (.cutY 0.230016258767
    (.cutY 0.2298831293835 (.leaf s97 s1) (.leaf s97 s2))
    (.cutY 0.2301493881505 (.leaf s97 s3) (.leaf s97 s4)))
    (.cutY 0.230548776301
    (.cutY 0.2304156469175 (.leaf s97 s5) (.leaf s97 s6))
    (.cutY 0.2306819056845 (.leaf s97 s7) (.leaf s97 s8))))
    (.cutY 0.231347552602
    (.cutY 0.231081293835
    (.cutY 0.2309481644515 (.leaf s97 s9) (.leaf s97 s10))
    (.cutY 0.2312144232185 (.leaf s97 s11) (.leaf s97 s12)))
    (.cutY 0.231613811369
    (.cutY 0.2314806819855 (.leaf s97 s13) (.leaf s97 s14))
    (.cutY 0.2317469407525 (.leaf s97 s15) (.leaf s97 s16)))))
    (.cutY 0.232945105204
    (.cutY 0.23241258767
    (.cutY 0.232146328903
    (.cutY 0.2320131995195 (.leaf s97 s17) (.leaf s97 s18))
    (.cutY 0.2322794582865 (.leaf s97 s19) (.leaf s97 s20)))
    (.cutY 0.232678846437
    (.cutY 0.2325457170535 (.leaf s97 s21) (.leaf s97 s22))
    (.cutY 0.2328119758205 (.leaf s97 s23) (.leaf s97 s24))))
    (.cutY 0.233477622738
    (.cutY 0.233211363971
    (.cutY 0.2330782345875 (.leaf s97 s25) (.leaf s97 s26))
    (.cutY 0.2333444933545 (.leaf s97 s27) (.leaf s97 s28)))
    (.cutY 0.233743881505
    (.cutY 0.2336107521215 (.leaf s97 s29) (.leaf s97 s30))
    (.cutY 0.2338770108885 (.leaf s97 s31)
    (.cutY 0.234010140272 (.leaf s97 s32) (.leaf s97 s33)))))))
    (.cutY 0.2362733397915
    (.cutY 0.2352083047235
    (.cutY 0.2346757871895
    (.cutY 0.2344095284225
    (.cutY 0.234276399039 (.leaf s97 s34) (.leaf s97 s35))
    (.cutY 0.234542657806 (.leaf s97 s36) (.leaf s97 s37)))
    (.cutY 0.2349420459565
    (.cutY 0.234808916573 (.leaf s97 s38) (.leaf s97 s39))
    (.cutY 0.23507517534 (.leaf s97 s40) (.leaf s97 s41))))
    (.cutY 0.2357408222575
    (.cutY 0.2354745634905
    (.cutY 0.235341434107 (.leaf s97 s42) (.leaf s97 s43))
    (.cutY 0.235607692874 (.leaf s97 s44) (.leaf s97 s45)))
    (.cutY 0.2360070810245
    (.cutY 0.235873951641 (.leaf s97 s46) (.leaf s97 s47))
    (.cutY 0.236140210408 (.leaf s97 s48) (.leaf s97 s49)))))
    (.cutY 0.2373383748595
    (.cutY 0.2368058573255
    (.cutY 0.2365395985585
    (.cutY 0.236406469175 (.leaf s97 s50) (.leaf s97 s51))
    (.cutY 0.236672727942 (.leaf s97 s52) (.leaf s97 s53)))
    (.cutY 0.2370721160925
    (.cutY 0.236938986709 (.leaf s97 s54) (.leaf s97 s55))
    (.cutY 0.237205245476 (.leaf s97 s56) (.leaf s97 s57))))
    (.cutY 0.2378708923935
    (.cutY 0.2376046336265
    (.cutY 0.237471504243 (.leaf s97 s58) (.leaf s97 s59))
    (.cutY 0.23773776301 (.leaf s97 s60) (.leaf s97 s61)))
    (.cutY 0.2381371511605
    (.cutY 0.238004021777 (.leaf s97 s62) (.leaf s97 s63))
    (.cutY 0.238270280544 (.leaf s97 s64)
    (.cutY 0.2384034099275 (.leaf s97 s65)
    (.cutX 0.08736502537375
    (.cutY 0.23846997461925 (.leaf s98 s99)
    (.cutX 0.087331743027875
    (.cutY 0.238503256965125 (.leaf s100 s101) (.leaf s102 s103)) (.leaf s104 s105)))
    (.cutX 0.087398307719625
    (.cutY 0.238436692273375 (.leaf s106 s107) (.leaf s108 s109)) (.leaf s110 s111))))))))))
private def col3 : Grid :=
  (.cutY 0.234010140272
    (.cutY 0.231880070136
    (.cutY 0.230815035068
    (.cutY 0.230282517534
    (.cutY 0.230016258767
    (.cutY 0.2298831293835 (.leaf s112 s1) (.leaf s112 s2))
    (.cutY 0.2301493881505 (.leaf s112 s3) (.leaf s112 s4)))
    (.cutY 0.230548776301
    (.cutY 0.2304156469175 (.leaf s112 s5) (.leaf s112 s6))
    (.cutY 0.2306819056845 (.leaf s112 s7) (.leaf s112 s8))))
    (.cutY 0.231347552602
    (.cutY 0.231081293835
    (.cutY 0.2309481644515 (.leaf s112 s9) (.leaf s112 s10))
    (.cutY 0.2312144232185 (.leaf s112 s11) (.leaf s112 s12)))
    (.cutY 0.231613811369
    (.cutY 0.2314806819855 (.leaf s112 s13) (.leaf s112 s14))
    (.cutY 0.2317469407525 (.leaf s112 s15) (.leaf s112 s16)))))
    (.cutY 0.232945105204
    (.cutY 0.23241258767
    (.cutY 0.232146328903
    (.cutY 0.2320131995195 (.leaf s112 s17) (.leaf s112 s18))
    (.cutY 0.2322794582865 (.leaf s112 s19) (.leaf s112 s20)))
    (.cutY 0.232678846437
    (.cutY 0.2325457170535 (.leaf s112 s21) (.leaf s112 s22))
    (.cutY 0.2328119758205 (.leaf s112 s23) (.leaf s112 s24))))
    (.cutY 0.233477622738
    (.cutY 0.233211363971
    (.cutY 0.2330782345875 (.leaf s112 s25) (.leaf s112 s26))
    (.cutY 0.2333444933545 (.leaf s112 s27) (.leaf s112 s28)))
    (.cutY 0.233743881505
    (.cutY 0.2336107521215 (.leaf s112 s29) (.leaf s112 s30))
    (.cutY 0.2338770108885 (.leaf s112 s31) (.leaf s112 s32))))))
    (.cutY 0.236140210408
    (.cutY 0.23507517534
    (.cutY 0.234542657806
    (.cutY 0.234276399039
    (.cutY 0.2341432696555 (.leaf s112 s33) (.leaf s112 s34))
    (.cutY 0.2344095284225 (.leaf s112 s35) (.leaf s112 s36)))
    (.cutY 0.234808916573
    (.cutY 0.2346757871895 (.leaf s112 s37) (.leaf s112 s38))
    (.cutY 0.2349420459565 (.leaf s112 s39) (.leaf s112 s40))))
    (.cutY 0.235607692874
    (.cutY 0.235341434107
    (.cutY 0.2352083047235 (.leaf s112 s41) (.leaf s112 s42))
    (.cutY 0.2354745634905 (.leaf s112 s43) (.leaf s112 s44)))
    (.cutY 0.235873951641
    (.cutY 0.2357408222575 (.leaf s112 s45) (.leaf s112 s46))
    (.cutY 0.2360070810245 (.leaf s112 s47) (.leaf s112 s48)))))
    (.cutY 0.237205245476
    (.cutY 0.236672727942
    (.cutY 0.236406469175
    (.cutY 0.2362733397915 (.leaf s112 s49) (.leaf s112 s50))
    (.cutY 0.2365395985585 (.leaf s112 s51) (.leaf s112 s52)))
    (.cutY 0.236938986709
    (.cutY 0.2368058573255 (.leaf s112 s53) (.leaf s112 s54))
    (.cutY 0.2370721160925 (.leaf s112 s55) (.leaf s112 s56))))
    (.cutY 0.23773776301
    (.cutY 0.237471504243
    (.cutY 0.2373383748595 (.leaf s112 s57) (.leaf s112 s58))
    (.cutY 0.2376046336265 (.leaf s112 s59) (.leaf s112 s60)))
    (.cutY 0.238004021777
    (.cutY 0.2378708923935 (.leaf s112 s61) (.leaf s112 s62))
    (.cutY 0.2381371511605 (.leaf s112 s63)
    (.cutY 0.238270280544 (.leaf s112 s64)
    (.cutX 0.08749815475725
    (.cutY 0.23833684523575 (.leaf s113 s114)
    (.cutX 0.087464872411375
    (.cutY 0.238370127581625 (.leaf s115 s116) (.leaf s117 s118)) (.leaf s119 s120)))
    (.cutX 0.087531437103125
    (.cutY 0.238303562889875 (.leaf s121 s122) (.leaf s123 s124)) (.leaf s125 s126))))))))))
private def col4 : Grid :=
  (.cutY 0.234010140272
    (.cutY 0.231880070136
    (.cutY 0.230815035068
    (.cutY 0.230282517534
    (.cutY 0.230016258767
    (.cutY 0.2298831293835 (.leaf s127 s1) (.leaf s127 s2))
    (.cutY 0.2301493881505 (.leaf s127 s3) (.leaf s127 s4)))
    (.cutY 0.230548776301
    (.cutY 0.2304156469175 (.leaf s127 s5) (.leaf s127 s6))
    (.cutY 0.2306819056845 (.leaf s127 s7) (.leaf s127 s8))))
    (.cutY 0.231347552602
    (.cutY 0.231081293835
    (.cutY 0.2309481644515 (.leaf s127 s9) (.leaf s127 s10))
    (.cutY 0.2312144232185 (.leaf s127 s11) (.leaf s127 s12)))
    (.cutY 0.231613811369
    (.cutY 0.2314806819855 (.leaf s127 s13) (.leaf s127 s14))
    (.cutY 0.2317469407525 (.leaf s127 s15) (.leaf s127 s16)))))
    (.cutY 0.232945105204
    (.cutY 0.23241258767
    (.cutY 0.232146328903
    (.cutY 0.2320131995195 (.leaf s127 s17) (.leaf s127 s18))
    (.cutY 0.2322794582865 (.leaf s127 s19) (.leaf s127 s20)))
    (.cutY 0.232678846437
    (.cutY 0.2325457170535 (.leaf s127 s21) (.leaf s127 s22))
    (.cutY 0.2328119758205 (.leaf s127 s23) (.leaf s127 s24))))
    (.cutY 0.233477622738
    (.cutY 0.233211363971
    (.cutY 0.2330782345875 (.leaf s127 s25) (.leaf s127 s26))
    (.cutY 0.2333444933545 (.leaf s127 s27) (.leaf s127 s28)))
    (.cutY 0.233743881505
    (.cutY 0.2336107521215 (.leaf s127 s29) (.leaf s127 s30))
    (.cutY 0.2338770108885 (.leaf s127 s31) (.leaf s127 s32))))))
    (.cutY 0.236140210408
    (.cutY 0.23507517534
    (.cutY 0.234542657806
    (.cutY 0.234276399039
    (.cutY 0.2341432696555 (.leaf s127 s33) (.leaf s127 s34))
    (.cutY 0.2344095284225 (.leaf s127 s35) (.leaf s127 s36)))
    (.cutY 0.234808916573
    (.cutY 0.2346757871895 (.leaf s127 s37) (.leaf s127 s38))
    (.cutY 0.2349420459565 (.leaf s127 s39) (.leaf s127 s40))))
    (.cutY 0.235607692874
    (.cutY 0.235341434107
    (.cutY 0.2352083047235 (.leaf s127 s41) (.leaf s127 s42))
    (.cutY 0.2354745634905 (.leaf s127 s43) (.leaf s127 s44)))
    (.cutY 0.235873951641
    (.cutY 0.2357408222575 (.leaf s127 s45) (.leaf s127 s46))
    (.cutY 0.2360070810245 (.leaf s127 s47) (.leaf s127 s48)))))
    (.cutY 0.237205245476
    (.cutY 0.236672727942
    (.cutY 0.236406469175
    (.cutY 0.2362733397915 (.leaf s127 s49) (.leaf s127 s50))
    (.cutY 0.2365395985585 (.leaf s127 s51) (.leaf s127 s52)))
    (.cutY 0.236938986709
    (.cutY 0.2368058573255 (.leaf s127 s53) (.leaf s127 s54))
    (.cutY 0.2370721160925 (.leaf s127 s55) (.leaf s127 s56))))
    (.cutY 0.23773776301
    (.cutY 0.237471504243
    (.cutY 0.2373383748595 (.leaf s127 s57) (.leaf s127 s58))
    (.cutY 0.2376046336265 (.leaf s127 s59) (.leaf s127 s60)))
    (.cutY 0.238004021777
    (.cutY 0.2378708923935 (.leaf s127 s61) (.leaf s127 s62))
    (.cutY 0.2381371511605 (.leaf s127 s63)
    (.cutX 0.08763128414075
    (.cutY 0.23820371585225 (.leaf s128 s129)
    (.cutX 0.087598001794875
    (.cutY 0.238236998198125 (.leaf s130 s131) (.leaf s132 s133)) (.leaf s134 s135)))
    (.cutX 0.087664566486625
    (.cutY 0.238170433506375 (.leaf s136 s137) (.leaf s138 s139)) (.leaf s140 s141)))))))))
private def col5 : Grid :=
  (.cutY 0.2338770108885
    (.cutY 0.2317469407525
    (.cutY 0.2306819056845
    (.cutY 0.2301493881505
    (.cutY 0.2298831293835 (.leaf s142 s1)
    (.cutY 0.230016258767 (.leaf s142 s2) (.leaf s142 s3)))
    (.cutY 0.2304156469175
    (.cutY 0.230282517534 (.leaf s142 s4) (.leaf s142 s5))
    (.cutY 0.230548776301 (.leaf s142 s6) (.leaf s142 s7))))
    (.cutY 0.2312144232185
    (.cutY 0.2309481644515
    (.cutY 0.230815035068 (.leaf s142 s8) (.leaf s142 s9))
    (.cutY 0.231081293835 (.leaf s142 s10) (.leaf s142 s11)))
    (.cutY 0.2314806819855
    (.cutY 0.231347552602 (.leaf s142 s12) (.leaf s142 s13))
    (.cutY 0.231613811369 (.leaf s142 s14) (.leaf s142 s15)))))
    (.cutY 0.2328119758205
    (.cutY 0.2322794582865
    (.cutY 0.2320131995195
    (.cutY 0.231880070136 (.leaf s142 s16) (.leaf s142 s17))
    (.cutY 0.232146328903 (.leaf s142 s18) (.leaf s142 s19)))
    (.cutY 0.2325457170535
    (.cutY 0.23241258767 (.leaf s142 s20) (.leaf s142 s21))
    (.cutY 0.232678846437 (.leaf s142 s22) (.leaf s142 s23))))
    (.cutY 0.2333444933545
    (.cutY 0.2330782345875
    (.cutY 0.232945105204 (.leaf s142 s24) (.leaf s142 s25))
    (.cutY 0.233211363971 (.leaf s142 s26) (.leaf s142 s27)))
    (.cutY 0.2336107521215
    (.cutY 0.233477622738 (.leaf s142 s28) (.leaf s142 s29))
    (.cutY 0.233743881505 (.leaf s142 s30) (.leaf s142 s31))))))
    (.cutY 0.2360070810245
    (.cutY 0.2349420459565
    (.cutY 0.2344095284225
    (.cutY 0.2341432696555
    (.cutY 0.234010140272 (.leaf s142 s32) (.leaf s142 s33))
    (.cutY 0.234276399039 (.leaf s142 s34) (.leaf s142 s35)))
    (.cutY 0.2346757871895
    (.cutY 0.234542657806 (.leaf s142 s36) (.leaf s142 s37))
    (.cutY 0.234808916573 (.leaf s142 s38) (.leaf s142 s39))))
    (.cutY 0.2354745634905
    (.cutY 0.2352083047235
    (.cutY 0.23507517534 (.leaf s142 s40) (.leaf s142 s41))
    (.cutY 0.235341434107 (.leaf s142 s42) (.leaf s142 s43)))
    (.cutY 0.2357408222575
    (.cutY 0.235607692874 (.leaf s142 s44) (.leaf s142 s45))
    (.cutY 0.235873951641 (.leaf s142 s46) (.leaf s142 s47)))))
    (.cutY 0.2370721160925
    (.cutY 0.2365395985585
    (.cutY 0.2362733397915
    (.cutY 0.236140210408 (.leaf s142 s48) (.leaf s142 s49))
    (.cutY 0.236406469175 (.leaf s142 s50) (.leaf s142 s51)))
    (.cutY 0.2368058573255
    (.cutY 0.236672727942 (.leaf s142 s52) (.leaf s142 s53))
    (.cutY 0.236938986709 (.leaf s142 s54) (.leaf s142 s55))))
    (.cutY 0.2376046336265
    (.cutY 0.2373383748595
    (.cutY 0.237205245476 (.leaf s142 s56) (.leaf s142 s57))
    (.cutY 0.237471504243 (.leaf s142 s58) (.leaf s142 s59)))
    (.cutY 0.2378708923935
    (.cutY 0.23773776301 (.leaf s142 s60) (.leaf s142 s61))
    (.cutY 0.238004021777 (.leaf s142 s62)
    (.cutX 0.08776441352425
    (.cutY 0.23807058646875 (.leaf s143 s144)
    (.cutX 0.087731131178375
    (.cutY 0.238103868814625 (.leaf s145 s146) (.leaf s147 s148)) (.leaf s149 s150)))
    (.cutX 0.087797695870125
    (.cutY 0.238037304122875 (.leaf s151 s152) (.leaf s153 s154)) (.leaf s155 s156)))))))))
private def col6 : Grid :=
  (.cutY 0.2338770108885
    (.cutY 0.2317469407525
    (.cutY 0.2306819056845
    (.cutY 0.2301493881505
    (.cutY 0.2298831293835 (.leaf s157 s1)
    (.cutY 0.230016258767 (.leaf s157 s2) (.leaf s157 s3)))
    (.cutY 0.2304156469175
    (.cutY 0.230282517534 (.leaf s157 s4) (.leaf s157 s5))
    (.cutY 0.230548776301 (.leaf s157 s6) (.leaf s157 s7))))
    (.cutY 0.2312144232185
    (.cutY 0.2309481644515
    (.cutY 0.230815035068 (.leaf s157 s8) (.leaf s157 s9))
    (.cutY 0.231081293835 (.leaf s157 s10) (.leaf s157 s11)))
    (.cutY 0.2314806819855
    (.cutY 0.231347552602 (.leaf s157 s12) (.leaf s157 s13))
    (.cutY 0.231613811369 (.leaf s157 s14) (.leaf s157 s15)))))
    (.cutY 0.2328119758205
    (.cutY 0.2322794582865
    (.cutY 0.2320131995195
    (.cutY 0.231880070136 (.leaf s157 s16) (.leaf s157 s17))
    (.cutY 0.232146328903 (.leaf s157 s18) (.leaf s157 s19)))
    (.cutY 0.2325457170535
    (.cutY 0.23241258767 (.leaf s157 s20) (.leaf s157 s21))
    (.cutY 0.232678846437 (.leaf s157 s22) (.leaf s157 s23))))
    (.cutY 0.2333444933545
    (.cutY 0.2330782345875
    (.cutY 0.232945105204 (.leaf s157 s24) (.leaf s157 s25))
    (.cutY 0.233211363971 (.leaf s157 s26) (.leaf s157 s27)))
    (.cutY 0.2336107521215
    (.cutY 0.233477622738 (.leaf s157 s28) (.leaf s157 s29))
    (.cutY 0.233743881505 (.leaf s157 s30) (.leaf s157 s31))))))
    (.cutY 0.235873951641
    (.cutY 0.234808916573
    (.cutY 0.234276399039
    (.cutY 0.234010140272 (.leaf s157 s32)
    (.cutY 0.2341432696555 (.leaf s157 s33) (.leaf s157 s34)))
    (.cutY 0.234542657806
    (.cutY 0.2344095284225 (.leaf s157 s35) (.leaf s157 s36))
    (.cutY 0.2346757871895 (.leaf s157 s37) (.leaf s157 s38))))
    (.cutY 0.235341434107
    (.cutY 0.23507517534
    (.cutY 0.2349420459565 (.leaf s157 s39) (.leaf s157 s40))
    (.cutY 0.2352083047235 (.leaf s157 s41) (.leaf s157 s42)))
    (.cutY 0.235607692874
    (.cutY 0.2354745634905 (.leaf s157 s43) (.leaf s157 s44))
    (.cutY 0.2357408222575 (.leaf s157 s45) (.leaf s157 s46)))))
    (.cutY 0.236938986709
    (.cutY 0.236406469175
    (.cutY 0.236140210408
    (.cutY 0.2360070810245 (.leaf s157 s47) (.leaf s157 s48))
    (.cutY 0.2362733397915 (.leaf s157 s49) (.leaf s157 s50)))
    (.cutY 0.236672727942
    (.cutY 0.2365395985585 (.leaf s157 s51) (.leaf s157 s52))
    (.cutY 0.2368058573255 (.leaf s157 s53) (.leaf s157 s54))))
    (.cutY 0.237471504243
    (.cutY 0.237205245476
    (.cutY 0.2370721160925 (.leaf s157 s55) (.leaf s157 s56))
    (.cutY 0.2373383748595 (.leaf s157 s57) (.leaf s157 s58)))
    (.cutY 0.23773776301
    (.cutY 0.2376046336265 (.leaf s157 s59) (.leaf s157 s60))
    (.cutY 0.2378708923935 (.leaf s157 s61)
    (.cutX 0.08789754290775
    (.cutY 0.23793745708525 (.leaf s158 s159)
    (.cutX 0.087864260561875
    (.cutY 0.237970739431125 (.leaf s160 s161) (.leaf s162 s163)) (.leaf s164 s165)))
    (.cutX 0.087930825253625
    (.cutY 0.237904174739375 (.leaf s166 s167) (.leaf s168 s169)) (.leaf s170 s171)))))))))
private def col7 : Grid :=
  (.cutY 0.233743881505
    (.cutY 0.2317469407525
    (.cutY 0.2306819056845
    (.cutY 0.2301493881505
    (.cutY 0.2298831293835 (.leaf s172 s1)
    (.cutY 0.230016258767 (.leaf s172 s2) (.leaf s172 s3)))
    (.cutY 0.2304156469175
    (.cutY 0.230282517534 (.leaf s172 s4) (.leaf s172 s5))
    (.cutY 0.230548776301 (.leaf s172 s6) (.leaf s172 s7))))
    (.cutY 0.2312144232185
    (.cutY 0.2309481644515
    (.cutY 0.230815035068 (.leaf s172 s8) (.leaf s172 s9))
    (.cutY 0.231081293835 (.leaf s172 s10) (.leaf s172 s11)))
    (.cutY 0.2314806819855
    (.cutY 0.231347552602 (.leaf s172 s12) (.leaf s172 s13))
    (.cutY 0.231613811369 (.leaf s172 s14) (.leaf s172 s15)))))
    (.cutY 0.232678846437
    (.cutY 0.232146328903
    (.cutY 0.231880070136 (.leaf s172 s16)
    (.cutY 0.2320131995195 (.leaf s172 s17) (.leaf s172 s18)))
    (.cutY 0.23241258767
    (.cutY 0.2322794582865 (.leaf s172 s19) (.leaf s172 s20))
    (.cutY 0.2325457170535 (.leaf s172 s21) (.leaf s172 s22))))
    (.cutY 0.233211363971
    (.cutY 0.232945105204
    (.cutY 0.2328119758205 (.leaf s172 s23) (.leaf s172 s24))
    (.cutY 0.2330782345875 (.leaf s172 s25) (.leaf s172 s26)))
    (.cutY 0.233477622738
    (.cutY 0.2333444933545 (.leaf s172 s27) (.leaf s172 s28))
    (.cutY 0.2336107521215 (.leaf s172 s29) (.leaf s172 s30))))))
    (.cutY 0.2357408222575
    (.cutY 0.2346757871895
    (.cutY 0.2341432696555
    (.cutY 0.2338770108885 (.leaf s172 s31)
    (.cutY 0.234010140272 (.leaf s172 s32) (.leaf s172 s33)))
    (.cutY 0.2344095284225
    (.cutY 0.234276399039 (.leaf s172 s34) (.leaf s172 s35))
    (.cutY 0.234542657806 (.leaf s172 s36) (.leaf s172 s37))))
    (.cutY 0.2352083047235
    (.cutY 0.2349420459565
    (.cutY 0.234808916573 (.leaf s172 s38) (.leaf s172 s39))
    (.cutY 0.23507517534 (.leaf s172 s40) (.leaf s172 s41)))
    (.cutY 0.2354745634905
    (.cutY 0.235341434107 (.leaf s172 s42) (.leaf s172 s43))
    (.cutY 0.235607692874 (.leaf s172 s44) (.leaf s172 s45)))))
    (.cutY 0.2368058573255
    (.cutY 0.2362733397915
    (.cutY 0.2360070810245
    (.cutY 0.235873951641 (.leaf s172 s46) (.leaf s172 s47))
    (.cutY 0.236140210408 (.leaf s172 s48) (.leaf s172 s49)))
    (.cutY 0.2365395985585
    (.cutY 0.236406469175 (.leaf s172 s50) (.leaf s172 s51))
    (.cutY 0.236672727942 (.leaf s172 s52) (.leaf s172 s53))))
    (.cutY 0.2373383748595
    (.cutY 0.2370721160925
    (.cutY 0.236938986709 (.leaf s172 s54) (.leaf s172 s55))
    (.cutY 0.237205245476 (.leaf s172 s56) (.leaf s172 s57)))
    (.cutY 0.2376046336265
    (.cutY 0.237471504243 (.leaf s172 s58) (.leaf s172 s59))
    (.cutY 0.23773776301 (.leaf s172 s60)
    (.cutX 0.08803067229125
    (.cutY 0.23780432770175 (.leaf s173 s174)
    (.cutX 0.087997389945375
    (.cutY 0.237837610047625 (.leaf s175 s176) (.leaf s177 s178)) (.leaf s179 s180)))
    (.cutX 0.088063954637125
    (.cutY 0.237771045355875 (.leaf s181 s182) (.leaf s183 s184)) (.leaf s185 s186)))))))))
private def col8 : Grid :=
  (.cutY 0.233743881505
    (.cutY 0.2317469407525
    (.cutY 0.2306819056845
    (.cutY 0.2301493881505
    (.cutY 0.2298831293835 (.leaf s187 s1)
    (.cutY 0.230016258767 (.leaf s187 s2) (.leaf s187 s3)))
    (.cutY 0.2304156469175
    (.cutY 0.230282517534 (.leaf s187 s4) (.leaf s187 s5))
    (.cutY 0.230548776301 (.leaf s187 s6) (.leaf s187 s7))))
    (.cutY 0.2312144232185
    (.cutY 0.2309481644515
    (.cutY 0.230815035068 (.leaf s187 s8) (.leaf s187 s9))
    (.cutY 0.231081293835 (.leaf s187 s10) (.leaf s187 s11)))
    (.cutY 0.2314806819855
    (.cutY 0.231347552602 (.leaf s187 s12) (.leaf s187 s13))
    (.cutY 0.231613811369 (.leaf s187 s14) (.leaf s187 s15)))))
    (.cutY 0.232678846437
    (.cutY 0.232146328903
    (.cutY 0.231880070136 (.leaf s187 s16)
    (.cutY 0.2320131995195 (.leaf s187 s17) (.leaf s187 s18)))
    (.cutY 0.23241258767
    (.cutY 0.2322794582865 (.leaf s187 s19) (.leaf s187 s20))
    (.cutY 0.2325457170535 (.leaf s187 s21) (.leaf s187 s22))))
    (.cutY 0.233211363971
    (.cutY 0.232945105204
    (.cutY 0.2328119758205 (.leaf s187 s23) (.leaf s187 s24))
    (.cutY 0.2330782345875 (.leaf s187 s25) (.leaf s187 s26)))
    (.cutY 0.233477622738
    (.cutY 0.2333444933545 (.leaf s187 s27) (.leaf s187 s28))
    (.cutY 0.2336107521215 (.leaf s187 s29) (.leaf s187 s30))))))
    (.cutY 0.2357408222575
    (.cutY 0.2346757871895
    (.cutY 0.2341432696555
    (.cutY 0.2338770108885 (.leaf s187 s31)
    (.cutY 0.234010140272 (.leaf s187 s32) (.leaf s187 s33)))
    (.cutY 0.2344095284225
    (.cutY 0.234276399039 (.leaf s187 s34) (.leaf s187 s35))
    (.cutY 0.234542657806 (.leaf s187 s36) (.leaf s187 s37))))
    (.cutY 0.2352083047235
    (.cutY 0.2349420459565
    (.cutY 0.234808916573 (.leaf s187 s38) (.leaf s187 s39))
    (.cutY 0.23507517534 (.leaf s187 s40) (.leaf s187 s41)))
    (.cutY 0.2354745634905
    (.cutY 0.235341434107 (.leaf s187 s42) (.leaf s187 s43))
    (.cutY 0.235607692874 (.leaf s187 s44) (.leaf s187 s45)))))
    (.cutY 0.236672727942
    (.cutY 0.236140210408
    (.cutY 0.235873951641 (.leaf s187 s46)
    (.cutY 0.2360070810245 (.leaf s187 s47) (.leaf s187 s48)))
    (.cutY 0.236406469175
    (.cutY 0.2362733397915 (.leaf s187 s49) (.leaf s187 s50))
    (.cutY 0.2365395985585 (.leaf s187 s51) (.leaf s187 s52))))
    (.cutY 0.237205245476
    (.cutY 0.236938986709
    (.cutY 0.2368058573255 (.leaf s187 s53) (.leaf s187 s54))
    (.cutY 0.2370721160925 (.leaf s187 s55) (.leaf s187 s56)))
    (.cutY 0.237471504243
    (.cutY 0.2373383748595 (.leaf s187 s57) (.leaf s187 s58))
    (.cutY 0.2376046336265 (.leaf s187 s59)
    (.cutX 0.08816380167475
    (.cutY 0.23767119831825 (.leaf s188 s189)
    (.cutX 0.088130519328875
    (.cutY 0.237704480664125 (.leaf s190 s191) (.leaf s192 s193)) (.leaf s194 s195)))
    (.cutX 0.088197084020625
    (.cutY 0.237637915972375 (.leaf s196 s197) (.leaf s198 s199)) (.leaf s200 s201)))))))))
private def col9 : Grid :=
  (.cutY 0.2336107521215
    (.cutY 0.231613811369
    (.cutY 0.2306819056845
    (.cutY 0.2301493881505
    (.cutY 0.2298831293835 (.leaf s202 s1)
    (.cutY 0.230016258767 (.leaf s202 s2) (.leaf s202 s3)))
    (.cutY 0.2304156469175
    (.cutY 0.230282517534 (.leaf s202 s4) (.leaf s202 s5))
    (.cutY 0.230548776301 (.leaf s202 s6) (.leaf s202 s7))))
    (.cutY 0.231081293835
    (.cutY 0.230815035068 (.leaf s202 s8)
    (.cutY 0.2309481644515 (.leaf s202 s9) (.leaf s202 s10)))
    (.cutY 0.231347552602
    (.cutY 0.2312144232185 (.leaf s202 s11) (.leaf s202 s12))
    (.cutY 0.2314806819855 (.leaf s202 s13) (.leaf s202 s14)))))
    (.cutY 0.2325457170535
    (.cutY 0.2320131995195
    (.cutY 0.2317469407525 (.leaf s202 s15)
    (.cutY 0.231880070136 (.leaf s202 s16) (.leaf s202 s17)))
    (.cutY 0.2322794582865
    (.cutY 0.232146328903 (.leaf s202 s18) (.leaf s202 s19))
    (.cutY 0.23241258767 (.leaf s202 s20) (.leaf s202 s21))))
    (.cutY 0.2330782345875
    (.cutY 0.2328119758205
    (.cutY 0.232678846437 (.leaf s202 s22) (.leaf s202 s23))
    (.cutY 0.232945105204 (.leaf s202 s24) (.leaf s202 s25)))
    (.cutY 0.2333444933545
    (.cutY 0.233211363971 (.leaf s202 s26) (.leaf s202 s27))
    (.cutY 0.233477622738 (.leaf s202 s28) (.leaf s202 s29))))))
    (.cutY 0.235607692874
    (.cutY 0.234542657806
    (.cutY 0.234010140272
    (.cutY 0.233743881505 (.leaf s202 s30)
    (.cutY 0.2338770108885 (.leaf s202 s31) (.leaf s202 s32)))
    (.cutY 0.234276399039
    (.cutY 0.2341432696555 (.leaf s202 s33) (.leaf s202 s34))
    (.cutY 0.2344095284225 (.leaf s202 s35) (.leaf s202 s36))))
    (.cutY 0.23507517534
    (.cutY 0.234808916573
    (.cutY 0.2346757871895 (.leaf s202 s37) (.leaf s202 s38))
    (.cutY 0.2349420459565 (.leaf s202 s39) (.leaf s202 s40)))
    (.cutY 0.235341434107
    (.cutY 0.2352083047235 (.leaf s202 s41) (.leaf s202 s42))
    (.cutY 0.2354745634905 (.leaf s202 s43) (.leaf s202 s44)))))
    (.cutY 0.2365395985585
    (.cutY 0.2360070810245
    (.cutY 0.2357408222575 (.leaf s202 s45)
    (.cutY 0.235873951641 (.leaf s202 s46) (.leaf s202 s47)))
    (.cutY 0.2362733397915
    (.cutY 0.236140210408 (.leaf s202 s48) (.leaf s202 s49))
    (.cutY 0.236406469175 (.leaf s202 s50) (.leaf s202 s51))))
    (.cutY 0.2370721160925
    (.cutY 0.2368058573255
    (.cutY 0.236672727942 (.leaf s202 s52) (.leaf s202 s53))
    (.cutY 0.236938986709 (.leaf s202 s54) (.leaf s202 s55)))
    (.cutY 0.2373383748595
    (.cutY 0.237205245476 (.leaf s202 s56) (.leaf s202 s57))
    (.cutY 0.237471504243 (.leaf s202 s58)
    (.cutX 0.08829693105825
    (.cutY 0.23753806893475 (.leaf s203 s204)
    (.cutX 0.088263648712375
    (.cutY 0.237571351280625 (.leaf s205 s206) (.leaf s207 s208)) (.leaf s209 s210)))
    (.cutX 0.088330213404125
    (.cutY 0.237504786588875 (.leaf s211 s212) (.leaf s213 s214)) (.leaf s215 s216)))))))))
private def col10 : Grid :=
  (.cutY 0.2336107521215
    (.cutY 0.231613811369
    (.cutY 0.2306819056845
    (.cutY 0.2301493881505
    (.cutY 0.2298831293835 (.leaf s217 s1)
    (.cutY 0.230016258767 (.leaf s217 s2) (.leaf s217 s3)))
    (.cutY 0.2304156469175
    (.cutY 0.230282517534 (.leaf s217 s4) (.leaf s217 s5))
    (.cutY 0.230548776301 (.leaf s217 s6) (.leaf s217 s7))))
    (.cutY 0.231081293835
    (.cutY 0.230815035068 (.leaf s217 s8)
    (.cutY 0.2309481644515 (.leaf s217 s9) (.leaf s217 s10)))
    (.cutY 0.231347552602
    (.cutY 0.2312144232185 (.leaf s217 s11) (.leaf s217 s12))
    (.cutY 0.2314806819855 (.leaf s217 s13) (.leaf s217 s14)))))
    (.cutY 0.2325457170535
    (.cutY 0.2320131995195
    (.cutY 0.2317469407525 (.leaf s217 s15)
    (.cutY 0.231880070136 (.leaf s217 s16) (.leaf s217 s17)))
    (.cutY 0.2322794582865
    (.cutY 0.232146328903 (.leaf s217 s18) (.leaf s217 s19))
    (.cutY 0.23241258767 (.leaf s217 s20) (.leaf s217 s21))))
    (.cutY 0.2330782345875
    (.cutY 0.2328119758205
    (.cutY 0.232678846437 (.leaf s217 s22) (.leaf s217 s23))
    (.cutY 0.232945105204 (.leaf s217 s24) (.leaf s217 s25)))
    (.cutY 0.2333444933545
    (.cutY 0.233211363971 (.leaf s217 s26) (.leaf s217 s27))
    (.cutY 0.233477622738 (.leaf s217 s28) (.leaf s217 s29))))))
    (.cutY 0.2354745634905
    (.cutY 0.234542657806
    (.cutY 0.234010140272
    (.cutY 0.233743881505 (.leaf s217 s30)
    (.cutY 0.2338770108885 (.leaf s217 s31) (.leaf s217 s32)))
    (.cutY 0.234276399039
    (.cutY 0.2341432696555 (.leaf s217 s33) (.leaf s217 s34))
    (.cutY 0.2344095284225 (.leaf s217 s35) (.leaf s217 s36))))
    (.cutY 0.2349420459565
    (.cutY 0.2346757871895 (.leaf s217 s37)
    (.cutY 0.234808916573 (.leaf s217 s38) (.leaf s217 s39)))
    (.cutY 0.2352083047235
    (.cutY 0.23507517534 (.leaf s217 s40) (.leaf s217 s41))
    (.cutY 0.235341434107 (.leaf s217 s42) (.leaf s217 s43)))))
    (.cutY 0.236406469175
    (.cutY 0.235873951641
    (.cutY 0.235607692874 (.leaf s217 s44)
    (.cutY 0.2357408222575 (.leaf s217 s45) (.leaf s217 s46)))
    (.cutY 0.236140210408
    (.cutY 0.2360070810245 (.leaf s217 s47) (.leaf s217 s48))
    (.cutY 0.2362733397915 (.leaf s217 s49) (.leaf s217 s50))))
    (.cutY 0.236938986709
    (.cutY 0.236672727942
    (.cutY 0.2365395985585 (.leaf s217 s51) (.leaf s217 s52))
    (.cutY 0.2368058573255 (.leaf s217 s53) (.leaf s217 s54)))
    (.cutY 0.237205245476
    (.cutY 0.2370721160925 (.leaf s217 s55) (.leaf s217 s56))
    (.cutY 0.2373383748595 (.leaf s217 s57)
    (.cutX 0.08843006044175
    (.cutY 0.23740493955125 (.leaf s218 s219)
    (.cutX 0.088396778095875
    (.cutY 0.237438221897125 (.leaf s220 s221) (.leaf s222 s223)) (.leaf s224 s225)))
    (.cutX 0.088463342787625
    (.cutY 0.237371657205375 (.leaf s226 s227) (.leaf s228 s229)) (.leaf s230 s231)))))))))
private def col11 : Grid :=
  (.cutY 0.233477622738
    (.cutY 0.231613811369
    (.cutY 0.2306819056845
    (.cutY 0.2301493881505
    (.cutY 0.2298831293835 (.leaf s232 s1)
    (.cutY 0.230016258767 (.leaf s232 s2) (.leaf s232 s3)))
    (.cutY 0.2304156469175
    (.cutY 0.230282517534 (.leaf s232 s4) (.leaf s232 s5))
    (.cutY 0.230548776301 (.leaf s232 s6) (.leaf s232 s7))))
    (.cutY 0.231081293835
    (.cutY 0.230815035068 (.leaf s232 s8)
    (.cutY 0.2309481644515 (.leaf s232 s9) (.leaf s232 s10)))
    (.cutY 0.231347552602
    (.cutY 0.2312144232185 (.leaf s232 s11) (.leaf s232 s12))
    (.cutY 0.2314806819855 (.leaf s232 s13) (.leaf s232 s14)))))
    (.cutY 0.2325457170535
    (.cutY 0.2320131995195
    (.cutY 0.2317469407525 (.leaf s232 s15)
    (.cutY 0.231880070136 (.leaf s232 s16) (.leaf s232 s17)))
    (.cutY 0.2322794582865
    (.cutY 0.232146328903 (.leaf s232 s18) (.leaf s232 s19))
    (.cutY 0.23241258767 (.leaf s232 s20) (.leaf s232 s21))))
    (.cutY 0.232945105204
    (.cutY 0.232678846437 (.leaf s232 s22)
    (.cutY 0.2328119758205 (.leaf s232 s23) (.leaf s232 s24)))
    (.cutY 0.233211363971
    (.cutY 0.2330782345875 (.leaf s232 s25) (.leaf s232 s26))
    (.cutY 0.2333444933545 (.leaf s232 s27) (.leaf s232 s28))))))
    (.cutY 0.235341434107
    (.cutY 0.2344095284225
    (.cutY 0.2338770108885
    (.cutY 0.2336107521215 (.leaf s232 s29)
    (.cutY 0.233743881505 (.leaf s232 s30) (.leaf s232 s31)))
    (.cutY 0.2341432696555
    (.cutY 0.234010140272 (.leaf s232 s32) (.leaf s232 s33))
    (.cutY 0.234276399039 (.leaf s232 s34) (.leaf s232 s35))))
    (.cutY 0.234808916573
    (.cutY 0.234542657806 (.leaf s232 s36)
    (.cutY 0.2346757871895 (.leaf s232 s37) (.leaf s232 s38)))
    (.cutY 0.23507517534
    (.cutY 0.2349420459565 (.leaf s232 s39) (.leaf s232 s40))
    (.cutY 0.2352083047235 (.leaf s232 s41) (.leaf s232 s42)))))
    (.cutY 0.2362733397915
    (.cutY 0.2357408222575
    (.cutY 0.2354745634905 (.leaf s232 s43)
    (.cutY 0.235607692874 (.leaf s232 s44) (.leaf s232 s45)))
    (.cutY 0.2360070810245
    (.cutY 0.235873951641 (.leaf s232 s46) (.leaf s232 s47))
    (.cutY 0.236140210408 (.leaf s232 s48) (.leaf s232 s49))))
    (.cutY 0.2368058573255
    (.cutY 0.2365395985585
    (.cutY 0.236406469175 (.leaf s232 s50) (.leaf s232 s51))
    (.cutY 0.236672727942 (.leaf s232 s52) (.leaf s232 s53)))
    (.cutY 0.2370721160925
    (.cutY 0.236938986709 (.leaf s232 s54) (.leaf s232 s55))
    (.cutY 0.237205245476 (.leaf s232 s56)
    (.cutX 0.08856318982525
    (.cutY 0.23727181016775 (.leaf s233 s234)
    (.cutX 0.088529907479375
    (.cutY 0.237305092513625 (.leaf s235 s236) (.leaf s237 s238)) (.leaf s239 s240)))
    (.cutX 0.088596472171125
    (.cutY 0.237238527821875 (.leaf s241 s242) (.leaf s243 s244)) (.leaf s245 s246)))))))))
private def col12 : Grid :=
  (.cutY 0.233477622738
    (.cutY 0.231613811369
    (.cutY 0.2306819056845
    (.cutY 0.2301493881505
    (.cutY 0.2298831293835 (.leaf s247 s1)
    (.cutY 0.230016258767 (.leaf s247 s2) (.leaf s247 s3)))
    (.cutY 0.2304156469175
    (.cutY 0.230282517534 (.leaf s247 s4) (.leaf s247 s5))
    (.cutY 0.230548776301 (.leaf s247 s6) (.leaf s247 s7))))
    (.cutY 0.231081293835
    (.cutY 0.230815035068 (.leaf s247 s8)
    (.cutY 0.2309481644515 (.leaf s247 s9) (.leaf s247 s10)))
    (.cutY 0.231347552602
    (.cutY 0.2312144232185 (.leaf s247 s11) (.leaf s247 s12))
    (.cutY 0.2314806819855 (.leaf s247 s13) (.leaf s247 s14)))))
    (.cutY 0.2325457170535
    (.cutY 0.2320131995195
    (.cutY 0.2317469407525 (.leaf s247 s15)
    (.cutY 0.231880070136 (.leaf s247 s16) (.leaf s247 s17)))
    (.cutY 0.2322794582865
    (.cutY 0.232146328903 (.leaf s247 s18) (.leaf s247 s19))
    (.cutY 0.23241258767 (.leaf s247 s20) (.leaf s247 s21))))
    (.cutY 0.232945105204
    (.cutY 0.232678846437 (.leaf s247 s22)
    (.cutY 0.2328119758205 (.leaf s247 s23) (.leaf s247 s24)))
    (.cutY 0.233211363971
    (.cutY 0.2330782345875 (.leaf s247 s25) (.leaf s247 s26))
    (.cutY 0.2333444933545 (.leaf s247 s27) (.leaf s247 s28))))))
    (.cutY 0.235341434107
    (.cutY 0.2344095284225
    (.cutY 0.2338770108885
    (.cutY 0.2336107521215 (.leaf s247 s29)
    (.cutY 0.233743881505 (.leaf s247 s30) (.leaf s247 s31)))
    (.cutY 0.2341432696555
    (.cutY 0.234010140272 (.leaf s247 s32) (.leaf s247 s33))
    (.cutY 0.234276399039 (.leaf s247 s34) (.leaf s247 s35))))
    (.cutY 0.234808916573
    (.cutY 0.234542657806 (.leaf s247 s36)
    (.cutY 0.2346757871895 (.leaf s247 s37) (.leaf s247 s38)))
    (.cutY 0.23507517534
    (.cutY 0.2349420459565 (.leaf s247 s39) (.leaf s247 s40))
    (.cutY 0.2352083047235 (.leaf s247 s41) (.leaf s247 s42)))))
    (.cutY 0.2362733397915
    (.cutY 0.2357408222575
    (.cutY 0.2354745634905 (.leaf s247 s43)
    (.cutY 0.235607692874 (.leaf s247 s44) (.leaf s247 s45)))
    (.cutY 0.2360070810245
    (.cutY 0.235873951641 (.leaf s247 s46) (.leaf s247 s47))
    (.cutY 0.236140210408 (.leaf s247 s48) (.leaf s247 s49))))
    (.cutY 0.236672727942
    (.cutY 0.236406469175 (.leaf s247 s50)
    (.cutY 0.2365395985585 (.leaf s247 s51) (.leaf s247 s52)))
    (.cutY 0.236938986709
    (.cutY 0.2368058573255 (.leaf s247 s53) (.leaf s247 s54))
    (.cutY 0.2370721160925 (.leaf s247 s55)
    (.cutX 0.08869631920875
    (.cutY 0.23713868078425 (.leaf s248 s249)
    (.cutX 0.088663036862875
    (.cutY 0.237171963130125 (.leaf s250 s251) (.leaf s252 s253)) (.leaf s254 s255)))
    (.cutX 0.088729601554625
    (.cutY 0.237105398438375 (.leaf s256 s257) (.leaf s258 s259)) (.leaf s260 s261)))))))))
private def col13 : Grid :=
  (.cutY 0.2333444933545
    (.cutY 0.2314806819855
    (.cutY 0.230548776301
    (.cutY 0.2301493881505
    (.cutY 0.2298831293835 (.leaf s262 s1)
    (.cutY 0.230016258767 (.leaf s262 s2) (.leaf s262 s3)))
    (.cutY 0.230282517534 (.leaf s262 s4)
    (.cutY 0.2304156469175 (.leaf s262 s5) (.leaf s262 s6))))
    (.cutY 0.2309481644515
    (.cutY 0.2306819056845 (.leaf s262 s7)
    (.cutY 0.230815035068 (.leaf s262 s8) (.leaf s262 s9)))
    (.cutY 0.2312144232185
    (.cutY 0.231081293835 (.leaf s262 s10) (.leaf s262 s11))
    (.cutY 0.231347552602 (.leaf s262 s12) (.leaf s262 s13)))))
    (.cutY 0.23241258767
    (.cutY 0.231880070136
    (.cutY 0.231613811369 (.leaf s262 s14)
    (.cutY 0.2317469407525 (.leaf s262 s15) (.leaf s262 s16)))
    (.cutY 0.232146328903
    (.cutY 0.2320131995195 (.leaf s262 s17) (.leaf s262 s18))
    (.cutY 0.2322794582865 (.leaf s262 s19) (.leaf s262 s20))))
    (.cutY 0.2328119758205
    (.cutY 0.2325457170535 (.leaf s262 s21)
    (.cutY 0.232678846437 (.leaf s262 s22) (.leaf s262 s23)))
    (.cutY 0.2330782345875
    (.cutY 0.232945105204 (.leaf s262 s24) (.leaf s262 s25))
    (.cutY 0.233211363971 (.leaf s262 s26) (.leaf s262 s27))))))
    (.cutY 0.2352083047235
    (.cutY 0.234276399039
    (.cutY 0.233743881505
    (.cutY 0.233477622738 (.leaf s262 s28)
    (.cutY 0.2336107521215 (.leaf s262 s29) (.leaf s262 s30)))
    (.cutY 0.234010140272
    (.cutY 0.2338770108885 (.leaf s262 s31) (.leaf s262 s32))
    (.cutY 0.2341432696555 (.leaf s262 s33) (.leaf s262 s34))))
    (.cutY 0.2346757871895
    (.cutY 0.2344095284225 (.leaf s262 s35)
    (.cutY 0.234542657806 (.leaf s262 s36) (.leaf s262 s37)))
    (.cutY 0.2349420459565
    (.cutY 0.234808916573 (.leaf s262 s38) (.leaf s262 s39))
    (.cutY 0.23507517534 (.leaf s262 s40) (.leaf s262 s41)))))
    (.cutY 0.236140210408
    (.cutY 0.235607692874
    (.cutY 0.235341434107 (.leaf s262 s42)
    (.cutY 0.2354745634905 (.leaf s262 s43) (.leaf s262 s44)))
    (.cutY 0.235873951641
    (.cutY 0.2357408222575 (.leaf s262 s45) (.leaf s262 s46))
    (.cutY 0.2360070810245 (.leaf s262 s47) (.leaf s262 s48))))
    (.cutY 0.2365395985585
    (.cutY 0.2362733397915 (.leaf s262 s49)
    (.cutY 0.236406469175 (.leaf s262 s50) (.leaf s262 s51)))
    (.cutY 0.2368058573255
    (.cutY 0.236672727942 (.leaf s262 s52) (.leaf s262 s53))
    (.cutY 0.236938986709 (.leaf s262 s54)
    (.cutX 0.08882944859225
    (.cutY 0.23700555140075 (.leaf s263 s264)
    (.cutX 0.088796166246375
    (.cutY 0.237038833746625 (.leaf s265 s266) (.leaf s267 s268)) (.leaf s269 s270)))
    (.cutX 0.088862730938125
    (.cutY 0.236972269054875 (.leaf s271 s272) (.leaf s273 s274)) (.leaf s275 s276)))))))))
private def col14 : Grid :=
  (.cutY 0.2333444933545
    (.cutY 0.2314806819855
    (.cutY 0.230548776301
    (.cutY 0.2301493881505
    (.cutY 0.2298831293835 (.leaf s277 s1)
    (.cutY 0.230016258767 (.leaf s277 s2) (.leaf s277 s3)))
    (.cutY 0.230282517534 (.leaf s277 s4)
    (.cutY 0.2304156469175 (.leaf s277 s5) (.leaf s277 s6))))
    (.cutY 0.2309481644515
    (.cutY 0.2306819056845 (.leaf s277 s7)
    (.cutY 0.230815035068 (.leaf s277 s8) (.leaf s277 s9)))
    (.cutY 0.2312144232185
    (.cutY 0.231081293835 (.leaf s277 s10) (.leaf s277 s11))
    (.cutY 0.231347552602 (.leaf s277 s12) (.leaf s277 s13)))))
    (.cutY 0.23241258767
    (.cutY 0.231880070136
    (.cutY 0.231613811369 (.leaf s277 s14)
    (.cutY 0.2317469407525 (.leaf s277 s15) (.leaf s277 s16)))
    (.cutY 0.232146328903
    (.cutY 0.2320131995195 (.leaf s277 s17) (.leaf s277 s18))
    (.cutY 0.2322794582865 (.leaf s277 s19) (.leaf s277 s20))))
    (.cutY 0.2328119758205
    (.cutY 0.2325457170535 (.leaf s277 s21)
    (.cutY 0.232678846437 (.leaf s277 s22) (.leaf s277 s23)))
    (.cutY 0.2330782345875
    (.cutY 0.232945105204 (.leaf s277 s24) (.leaf s277 s25))
    (.cutY 0.233211363971 (.leaf s277 s26) (.leaf s277 s27))))))
    (.cutY 0.23507517534
    (.cutY 0.2341432696555
    (.cutY 0.233743881505
    (.cutY 0.233477622738 (.leaf s277 s28)
    (.cutY 0.2336107521215 (.leaf s277 s29) (.leaf s277 s30)))
    (.cutY 0.2338770108885 (.leaf s277 s31)
    (.cutY 0.234010140272 (.leaf s277 s32) (.leaf s277 s33))))
    (.cutY 0.234542657806
    (.cutY 0.234276399039 (.leaf s277 s34)
    (.cutY 0.2344095284225 (.leaf s277 s35) (.leaf s277 s36)))
    (.cutY 0.234808916573
    (.cutY 0.2346757871895 (.leaf s277 s37) (.leaf s277 s38))
    (.cutY 0.2349420459565 (.leaf s277 s39) (.leaf s277 s40)))))
    (.cutY 0.2360070810245
    (.cutY 0.2354745634905
    (.cutY 0.2352083047235 (.leaf s277 s41)
    (.cutY 0.235341434107 (.leaf s277 s42) (.leaf s277 s43)))
    (.cutY 0.2357408222575
    (.cutY 0.235607692874 (.leaf s277 s44) (.leaf s277 s45))
    (.cutY 0.235873951641 (.leaf s277 s46) (.leaf s277 s47))))
    (.cutY 0.236406469175
    (.cutY 0.236140210408 (.leaf s277 s48)
    (.cutY 0.2362733397915 (.leaf s277 s49) (.leaf s277 s50)))
    (.cutY 0.236672727942
    (.cutY 0.2365395985585 (.leaf s277 s51) (.leaf s277 s52))
    (.cutY 0.2368058573255 (.leaf s277 s53)
    (.cutX 0.08896257797575
    (.cutY 0.23687242201725 (.leaf s278 s279)
    (.cutX 0.088929295629875
    (.cutY 0.236905704363125 (.leaf s280 s281) (.leaf s282 s283)) (.leaf s284 s285)))
    (.cutX 0.088995860321625
    (.cutY 0.236839139671375 (.leaf s286 s287) (.leaf s288 s289)) (.leaf s290 s291)))))))))
private def col15 : Grid :=
  (.cutY 0.233211363971
    (.cutY 0.2314806819855
    (.cutY 0.230548776301
    (.cutY 0.2301493881505
    (.cutY 0.2298831293835 (.leaf s292 s1)
    (.cutY 0.230016258767 (.leaf s292 s2) (.leaf s292 s3)))
    (.cutY 0.230282517534 (.leaf s292 s4)
    (.cutY 0.2304156469175 (.leaf s292 s5) (.leaf s292 s6))))
    (.cutY 0.2309481644515
    (.cutY 0.2306819056845 (.leaf s292 s7)
    (.cutY 0.230815035068 (.leaf s292 s8) (.leaf s292 s9)))
    (.cutY 0.2312144232185
    (.cutY 0.231081293835 (.leaf s292 s10) (.leaf s292 s11))
    (.cutY 0.231347552602 (.leaf s292 s12) (.leaf s292 s13)))))
    (.cutY 0.2322794582865
    (.cutY 0.231880070136
    (.cutY 0.231613811369 (.leaf s292 s14)
    (.cutY 0.2317469407525 (.leaf s292 s15) (.leaf s292 s16)))
    (.cutY 0.2320131995195 (.leaf s292 s17)
    (.cutY 0.232146328903 (.leaf s292 s18) (.leaf s292 s19))))
    (.cutY 0.232678846437
    (.cutY 0.23241258767 (.leaf s292 s20)
    (.cutY 0.2325457170535 (.leaf s292 s21) (.leaf s292 s22)))
    (.cutY 0.232945105204
    (.cutY 0.2328119758205 (.leaf s292 s23) (.leaf s292 s24))
    (.cutY 0.2330782345875 (.leaf s292 s25) (.leaf s292 s26))))))
    (.cutY 0.2349420459565
    (.cutY 0.234010140272
    (.cutY 0.2336107521215
    (.cutY 0.2333444933545 (.leaf s292 s27)
    (.cutY 0.233477622738 (.leaf s292 s28) (.leaf s292 s29)))
    (.cutY 0.233743881505 (.leaf s292 s30)
    (.cutY 0.2338770108885 (.leaf s292 s31) (.leaf s292 s32))))
    (.cutY 0.2344095284225
    (.cutY 0.2341432696555 (.leaf s292 s33)
    (.cutY 0.234276399039 (.leaf s292 s34) (.leaf s292 s35)))
    (.cutY 0.2346757871895
    (.cutY 0.234542657806 (.leaf s292 s36) (.leaf s292 s37))
    (.cutY 0.234808916573 (.leaf s292 s38) (.leaf s292 s39)))))
    (.cutY 0.235873951641
    (.cutY 0.235341434107
    (.cutY 0.23507517534 (.leaf s292 s40)
    (.cutY 0.2352083047235 (.leaf s292 s41) (.leaf s292 s42)))
    (.cutY 0.235607692874
    (.cutY 0.2354745634905 (.leaf s292 s43) (.leaf s292 s44))
    (.cutY 0.2357408222575 (.leaf s292 s45) (.leaf s292 s46))))
    (.cutY 0.2362733397915
    (.cutY 0.2360070810245 (.leaf s292 s47)
    (.cutY 0.236140210408 (.leaf s292 s48) (.leaf s292 s49)))
    (.cutY 0.2365395985585
    (.cutY 0.236406469175 (.leaf s292 s50) (.leaf s292 s51))
    (.cutY 0.236672727942 (.leaf s292 s52)
    (.cutX 0.08909570735925
    (.cutY 0.23673929263375 (.leaf s293 s294)
    (.cutX 0.089062425013375
    (.cutY 0.236772574979625 (.leaf s295 s296) (.leaf s297 s298)) (.leaf s299 s300)))
    (.cutX 0.089128989705125
    (.cutY 0.236706010287875 (.leaf s301 s302) (.leaf s303 s304)) (.leaf s305 s306)))))))))
private def col16 : Grid :=
  (.cutY 0.233211363971
    (.cutY 0.2314806819855
    (.cutY 0.230548776301
    (.cutY 0.2301493881505
    (.cutY 0.2298831293835 (.leaf s307 s1)
    (.cutY 0.230016258767 (.leaf s307 s2) (.leaf s307 s3)))
    (.cutY 0.230282517534 (.leaf s307 s4)
    (.cutY 0.2304156469175 (.leaf s307 s5) (.leaf s307 s6))))
    (.cutY 0.2309481644515
    (.cutY 0.2306819056845 (.leaf s307 s7)
    (.cutY 0.230815035068 (.leaf s307 s8) (.leaf s307 s9)))
    (.cutY 0.2312144232185
    (.cutY 0.231081293835 (.leaf s307 s10) (.leaf s307 s11))
    (.cutY 0.231347552602 (.leaf s307 s12) (.leaf s307 s13)))))
    (.cutY 0.2322794582865
    (.cutY 0.231880070136
    (.cutY 0.231613811369 (.leaf s307 s14)
    (.cutY 0.2317469407525 (.leaf s307 s15) (.leaf s307 s16)))
    (.cutY 0.2320131995195 (.leaf s307 s17)
    (.cutY 0.232146328903 (.leaf s307 s18) (.leaf s307 s19))))
    (.cutY 0.232678846437
    (.cutY 0.23241258767 (.leaf s307 s20)
    (.cutY 0.2325457170535 (.leaf s307 s21) (.leaf s307 s22)))
    (.cutY 0.232945105204
    (.cutY 0.2328119758205 (.leaf s307 s23) (.leaf s307 s24))
    (.cutY 0.2330782345875 (.leaf s307 s25) (.leaf s307 s26))))))
    (.cutY 0.2349420459565
    (.cutY 0.234010140272
    (.cutY 0.2336107521215
    (.cutY 0.2333444933545 (.leaf s307 s27)
    (.cutY 0.233477622738 (.leaf s307 s28) (.leaf s307 s29)))
    (.cutY 0.233743881505 (.leaf s307 s30)
    (.cutY 0.2338770108885 (.leaf s307 s31) (.leaf s307 s32))))
    (.cutY 0.2344095284225
    (.cutY 0.2341432696555 (.leaf s307 s33)
    (.cutY 0.234276399039 (.leaf s307 s34) (.leaf s307 s35)))
    (.cutY 0.2346757871895
    (.cutY 0.234542657806 (.leaf s307 s36) (.leaf s307 s37))
    (.cutY 0.234808916573 (.leaf s307 s38) (.leaf s307 s39)))))
    (.cutY 0.2357408222575
    (.cutY 0.235341434107
    (.cutY 0.23507517534 (.leaf s307 s40)
    (.cutY 0.2352083047235 (.leaf s307 s41) (.leaf s307 s42)))
    (.cutY 0.2354745634905 (.leaf s307 s43)
    (.cutY 0.235607692874 (.leaf s307 s44) (.leaf s307 s45))))
    (.cutY 0.236140210408
    (.cutY 0.235873951641 (.leaf s307 s46)
    (.cutY 0.2360070810245 (.leaf s307 s47) (.leaf s307 s48)))
    (.cutY 0.236406469175
    (.cutY 0.2362733397915 (.leaf s307 s49) (.leaf s307 s50))
    (.cutY 0.2365395985585 (.leaf s307 s51)
    (.cutX 0.08922883674275
    (.cutY 0.23660616325025 (.leaf s308 s309)
    (.cutX 0.089195554396875
    (.cutY 0.236639445596125 (.leaf s310 s311) (.leaf s312 s313)) (.leaf s314 s315)))
    (.cutX 0.089262119088625
    (.cutY 0.236572880904375 (.leaf s316 s317) (.leaf s318 s319)) (.leaf s320 s321)))))))))
private def col17 : Grid :=
  (.cutY 0.2330782345875
    (.cutY 0.231347552602
    (.cutY 0.230548776301
    (.cutY 0.2301493881505
    (.cutY 0.2298831293835 (.leaf s322 s1)
    (.cutY 0.230016258767 (.leaf s322 s2) (.leaf s322 s3)))
    (.cutY 0.230282517534 (.leaf s322 s4)
    (.cutY 0.2304156469175 (.leaf s322 s5) (.leaf s322 s6))))
    (.cutY 0.2309481644515
    (.cutY 0.2306819056845 (.leaf s322 s7)
    (.cutY 0.230815035068 (.leaf s322 s8) (.leaf s322 s9)))
    (.cutY 0.231081293835 (.leaf s322 s10)
    (.cutY 0.2312144232185 (.leaf s322 s11) (.leaf s322 s12)))))
    (.cutY 0.232146328903
    (.cutY 0.2317469407525
    (.cutY 0.2314806819855 (.leaf s322 s13)
    (.cutY 0.231613811369 (.leaf s322 s14) (.leaf s322 s15)))
    (.cutY 0.231880070136 (.leaf s322 s16)
    (.cutY 0.2320131995195 (.leaf s322 s17) (.leaf s322 s18))))
    (.cutY 0.2325457170535
    (.cutY 0.2322794582865 (.leaf s322 s19)
    (.cutY 0.23241258767 (.leaf s322 s20) (.leaf s322 s21)))
    (.cutY 0.2328119758205
    (.cutY 0.232678846437 (.leaf s322 s22) (.leaf s322 s23))
    (.cutY 0.232945105204 (.leaf s322 s24) (.leaf s322 s25))))))
    (.cutY 0.234808916573
    (.cutY 0.2338770108885
    (.cutY 0.233477622738
    (.cutY 0.233211363971 (.leaf s322 s26)
    (.cutY 0.2333444933545 (.leaf s322 s27) (.leaf s322 s28)))
    (.cutY 0.2336107521215 (.leaf s322 s29)
    (.cutY 0.233743881505 (.leaf s322 s30) (.leaf s322 s31))))
    (.cutY 0.234276399039
    (.cutY 0.234010140272 (.leaf s322 s32)
    (.cutY 0.2341432696555 (.leaf s322 s33) (.leaf s322 s34)))
    (.cutY 0.234542657806
    (.cutY 0.2344095284225 (.leaf s322 s35) (.leaf s322 s36))
    (.cutY 0.2346757871895 (.leaf s322 s37) (.leaf s322 s38)))))
    (.cutY 0.235607692874
    (.cutY 0.2352083047235
    (.cutY 0.2349420459565 (.leaf s322 s39)
    (.cutY 0.23507517534 (.leaf s322 s40) (.leaf s322 s41)))
    (.cutY 0.235341434107 (.leaf s322 s42)
    (.cutY 0.2354745634905 (.leaf s322 s43) (.leaf s322 s44))))
    (.cutY 0.2360070810245
    (.cutY 0.2357408222575 (.leaf s322 s45)
    (.cutY 0.235873951641 (.leaf s322 s46) (.leaf s322 s47)))
    (.cutY 0.2362733397915
    (.cutY 0.236140210408 (.leaf s322 s48) (.leaf s322 s49))
    (.cutY 0.236406469175 (.leaf s322 s50)
    (.cutX 0.08936196612625
    (.cutY 0.23647303386675 (.leaf s323 s324)
    (.cutX 0.089328683780375
    (.cutY 0.236506316212625 (.leaf s325 s326) (.leaf s327 s328)) (.leaf s329 s330)))
    (.cutX 0.089395248472125
    (.cutY 0.236439751520875 (.leaf s331 s332) (.leaf s333 s334)) (.leaf s335 s336)))))))))
private def col18 : Grid :=
  (.cutY 0.2330782345875
    (.cutY 0.231347552602
    (.cutY 0.230548776301
    (.cutY 0.2301493881505
    (.cutY 0.2298831293835 (.leaf s337 s1)
    (.cutY 0.230016258767 (.leaf s337 s2) (.leaf s337 s3)))
    (.cutY 0.230282517534 (.leaf s337 s4)
    (.cutY 0.2304156469175 (.leaf s337 s5) (.leaf s337 s6))))
    (.cutY 0.2309481644515
    (.cutY 0.2306819056845 (.leaf s337 s7)
    (.cutY 0.230815035068 (.leaf s337 s8) (.leaf s337 s9)))
    (.cutY 0.231081293835 (.leaf s337 s10)
    (.cutY 0.2312144232185 (.leaf s337 s11) (.leaf s337 s12)))))
    (.cutY 0.232146328903
    (.cutY 0.2317469407525
    (.cutY 0.2314806819855 (.leaf s337 s13)
    (.cutY 0.231613811369 (.leaf s337 s14) (.leaf s337 s15)))
    (.cutY 0.231880070136 (.leaf s337 s16)
    (.cutY 0.2320131995195 (.leaf s337 s17) (.leaf s337 s18))))
    (.cutY 0.2325457170535
    (.cutY 0.2322794582865 (.leaf s337 s19)
    (.cutY 0.23241258767 (.leaf s337 s20) (.leaf s337 s21)))
    (.cutY 0.2328119758205
    (.cutY 0.232678846437 (.leaf s337 s22) (.leaf s337 s23))
    (.cutY 0.232945105204 (.leaf s337 s24) (.leaf s337 s25))))))
    (.cutY 0.2346757871895
    (.cutY 0.2338770108885
    (.cutY 0.233477622738
    (.cutY 0.233211363971 (.leaf s337 s26)
    (.cutY 0.2333444933545 (.leaf s337 s27) (.leaf s337 s28)))
    (.cutY 0.2336107521215 (.leaf s337 s29)
    (.cutY 0.233743881505 (.leaf s337 s30) (.leaf s337 s31))))
    (.cutY 0.234276399039
    (.cutY 0.234010140272 (.leaf s337 s32)
    (.cutY 0.2341432696555 (.leaf s337 s33) (.leaf s337 s34)))
    (.cutY 0.2344095284225 (.leaf s337 s35)
    (.cutY 0.234542657806 (.leaf s337 s36) (.leaf s337 s37)))))
    (.cutY 0.2354745634905
    (.cutY 0.23507517534
    (.cutY 0.234808916573 (.leaf s337 s38)
    (.cutY 0.2349420459565 (.leaf s337 s39) (.leaf s337 s40)))
    (.cutY 0.2352083047235 (.leaf s337 s41)
    (.cutY 0.235341434107 (.leaf s337 s42) (.leaf s337 s43))))
    (.cutY 0.235873951641
    (.cutY 0.235607692874 (.leaf s337 s44)
    (.cutY 0.2357408222575 (.leaf s337 s45) (.leaf s337 s46)))
    (.cutY 0.236140210408
    (.cutY 0.2360070810245 (.leaf s337 s47) (.leaf s337 s48))
    (.cutY 0.2362733397915 (.leaf s337 s49)
    (.cutX 0.08949509550975
    (.cutY 0.23633990448325 (.leaf s338 s339)
    (.cutX 0.089461813163875
    (.cutY 0.236373186829125 (.leaf s340 s341) (.leaf s342 s343)) (.leaf s344 s345)))
    (.cutX 0.089528377855625
    (.cutY 0.236306622137375 (.leaf s346 s347) (.leaf s348 s349)) (.leaf s350 s351)))))))))
private def col19 : Grid :=
  (.cutY 0.232945105204
    (.cutY 0.231347552602
    (.cutY 0.230548776301
    (.cutY 0.2301493881505
    (.cutY 0.2298831293835 (.leaf s352 s1)
    (.cutY 0.230016258767 (.leaf s352 s2) (.leaf s352 s3)))
    (.cutY 0.230282517534 (.leaf s352 s4)
    (.cutY 0.2304156469175 (.leaf s352 s5) (.leaf s352 s6))))
    (.cutY 0.2309481644515
    (.cutY 0.2306819056845 (.leaf s352 s7)
    (.cutY 0.230815035068 (.leaf s352 s8) (.leaf s352 s9)))
    (.cutY 0.231081293835 (.leaf s352 s10)
    (.cutY 0.2312144232185 (.leaf s352 s11) (.leaf s352 s12)))))
    (.cutY 0.232146328903
    (.cutY 0.2317469407525
    (.cutY 0.2314806819855 (.leaf s352 s13)
    (.cutY 0.231613811369 (.leaf s352 s14) (.leaf s352 s15)))
    (.cutY 0.231880070136 (.leaf s352 s16)
    (.cutY 0.2320131995195 (.leaf s352 s17) (.leaf s352 s18))))
    (.cutY 0.2325457170535
    (.cutY 0.2322794582865 (.leaf s352 s19)
    (.cutY 0.23241258767 (.leaf s352 s20) (.leaf s352 s21)))
    (.cutY 0.232678846437 (.leaf s352 s22)
    (.cutY 0.2328119758205 (.leaf s352 s23) (.leaf s352 s24))))))
    (.cutY 0.234542657806
    (.cutY 0.233743881505
    (.cutY 0.2333444933545
    (.cutY 0.2330782345875 (.leaf s352 s25)
    (.cutY 0.233211363971 (.leaf s352 s26) (.leaf s352 s27)))
    (.cutY 0.233477622738 (.leaf s352 s28)
    (.cutY 0.2336107521215 (.leaf s352 s29) (.leaf s352 s30))))
    (.cutY 0.2341432696555
    (.cutY 0.2338770108885 (.leaf s352 s31)
    (.cutY 0.234010140272 (.leaf s352 s32) (.leaf s352 s33)))
    (.cutY 0.234276399039 (.leaf s352 s34)
    (.cutY 0.2344095284225 (.leaf s352 s35) (.leaf s352 s36)))))
    (.cutY 0.235341434107
    (.cutY 0.2349420459565
    (.cutY 0.2346757871895 (.leaf s352 s37)
    (.cutY 0.234808916573 (.leaf s352 s38) (.leaf s352 s39)))
    (.cutY 0.23507517534 (.leaf s352 s40)
    (.cutY 0.2352083047235 (.leaf s352 s41) (.leaf s352 s42))))
    (.cutY 0.2357408222575
    (.cutY 0.2354745634905 (.leaf s352 s43)
    (.cutY 0.235607692874 (.leaf s352 s44) (.leaf s352 s45)))
    (.cutY 0.2360070810245
    (.cutY 0.235873951641 (.leaf s352 s46) (.leaf s352 s47))
    (.cutY 0.236140210408 (.leaf s352 s48)
    (.cutX 0.08962822489325
    (.cutY 0.23620677509975 (.leaf s353 s354)
    (.cutX 0.089594942547375
    (.cutY 0.236240057445625 (.leaf s355 s356) (.leaf s357 s358)) (.leaf s359 s360)))
    (.cutX 0.089661507239125
    (.cutY 0.236173492753875 (.leaf s361 s362) (.leaf s363 s364)) (.leaf s365 s366)))))))))
private def col20 : Grid :=
  (.cutY 0.232945105204
    (.cutY 0.231347552602
    (.cutY 0.230548776301
    (.cutY 0.2301493881505
    (.cutY 0.2298831293835 (.leaf s367 s1)
    (.cutY 0.230016258767 (.leaf s367 s2) (.leaf s367 s3)))
    (.cutY 0.230282517534 (.leaf s367 s4)
    (.cutY 0.2304156469175 (.leaf s367 s5) (.leaf s367 s6))))
    (.cutY 0.2309481644515
    (.cutY 0.2306819056845 (.leaf s367 s7)
    (.cutY 0.230815035068 (.leaf s367 s8) (.leaf s367 s9)))
    (.cutY 0.231081293835 (.leaf s367 s10)
    (.cutY 0.2312144232185 (.leaf s367 s11) (.leaf s367 s12)))))
    (.cutY 0.232146328903
    (.cutY 0.2317469407525
    (.cutY 0.2314806819855 (.leaf s367 s13)
    (.cutY 0.231613811369 (.leaf s367 s14) (.leaf s367 s15)))
    (.cutY 0.231880070136 (.leaf s367 s16)
    (.cutY 0.2320131995195 (.leaf s367 s17) (.leaf s367 s18))))
    (.cutY 0.2325457170535
    (.cutY 0.2322794582865 (.leaf s367 s19)
    (.cutY 0.23241258767 (.leaf s367 s20) (.leaf s367 s21)))
    (.cutY 0.232678846437 (.leaf s367 s22)
    (.cutY 0.2328119758205 (.leaf s367 s23) (.leaf s367 s24))))))
    (.cutY 0.234542657806
    (.cutY 0.233743881505
    (.cutY 0.2333444933545
    (.cutY 0.2330782345875 (.leaf s367 s25)
    (.cutY 0.233211363971 (.leaf s367 s26) (.leaf s367 s27)))
    (.cutY 0.233477622738 (.leaf s367 s28)
    (.cutY 0.2336107521215 (.leaf s367 s29) (.leaf s367 s30))))
    (.cutY 0.2341432696555
    (.cutY 0.2338770108885 (.leaf s367 s31)
    (.cutY 0.234010140272 (.leaf s367 s32) (.leaf s367 s33)))
    (.cutY 0.234276399039 (.leaf s367 s34)
    (.cutY 0.2344095284225 (.leaf s367 s35) (.leaf s367 s36)))))
    (.cutY 0.235341434107
    (.cutY 0.2349420459565
    (.cutY 0.2346757871895 (.leaf s367 s37)
    (.cutY 0.234808916573 (.leaf s367 s38) (.leaf s367 s39)))
    (.cutY 0.23507517534 (.leaf s367 s40)
    (.cutY 0.2352083047235 (.leaf s367 s41) (.leaf s367 s42))))
    (.cutY 0.2357408222575
    (.cutY 0.2354745634905 (.leaf s367 s43)
    (.cutY 0.235607692874 (.leaf s367 s44) (.leaf s367 s45)))
    (.cutY 0.235873951641 (.leaf s367 s46)
    (.cutY 0.2360070810245 (.leaf s367 s47)
    (.cutX 0.08976135427675
    (.cutY 0.23607364571625 (.leaf s368 s369)
    (.cutX 0.089728071930875
    (.cutY 0.236106928062125 (.leaf s370 s371) (.leaf s372 s373)) (.leaf s374 s375)))
    (.cutX 0.089794636622625
    (.cutY 0.236040363370375 (.leaf s376 s377) (.leaf s378 s379)) (.leaf s380 s381)))))))))
private def col21 : Grid :=
  (.cutY 0.2328119758205
    (.cutY 0.2312144232185
    (.cutY 0.2304156469175
    (.cutY 0.230016258767
    (.cutY 0.2298831293835 (.leaf s382 s1) (.leaf s382 s2))
    (.cutY 0.2301493881505 (.leaf s382 s3)
    (.cutY 0.230282517534 (.leaf s382 s4) (.leaf s382 s5))))
    (.cutY 0.230815035068
    (.cutY 0.230548776301 (.leaf s382 s6)
    (.cutY 0.2306819056845 (.leaf s382 s7) (.leaf s382 s8)))
    (.cutY 0.2309481644515 (.leaf s382 s9)
    (.cutY 0.231081293835 (.leaf s382 s10) (.leaf s382 s11)))))
    (.cutY 0.2320131995195
    (.cutY 0.231613811369
    (.cutY 0.231347552602 (.leaf s382 s12)
    (.cutY 0.2314806819855 (.leaf s382 s13) (.leaf s382 s14)))
    (.cutY 0.2317469407525 (.leaf s382 s15)
    (.cutY 0.231880070136 (.leaf s382 s16) (.leaf s382 s17))))
    (.cutY 0.23241258767
    (.cutY 0.232146328903 (.leaf s382 s18)
    (.cutY 0.2322794582865 (.leaf s382 s19) (.leaf s382 s20)))
    (.cutY 0.2325457170535 (.leaf s382 s21)
    (.cutY 0.232678846437 (.leaf s382 s22) (.leaf s382 s23))))))
    (.cutY 0.2344095284225
    (.cutY 0.2336107521215
    (.cutY 0.233211363971
    (.cutY 0.232945105204 (.leaf s382 s24)
    (.cutY 0.2330782345875 (.leaf s382 s25) (.leaf s382 s26)))
    (.cutY 0.2333444933545 (.leaf s382 s27)
    (.cutY 0.233477622738 (.leaf s382 s28) (.leaf s382 s29))))
    (.cutY 0.234010140272
    (.cutY 0.233743881505 (.leaf s382 s30)
    (.cutY 0.2338770108885 (.leaf s382 s31) (.leaf s382 s32)))
    (.cutY 0.2341432696555 (.leaf s382 s33)
    (.cutY 0.234276399039 (.leaf s382 s34) (.leaf s382 s35)))))
    (.cutY 0.2352083047235
    (.cutY 0.234808916573
    (.cutY 0.234542657806 (.leaf s382 s36)
    (.cutY 0.2346757871895 (.leaf s382 s37) (.leaf s382 s38)))
    (.cutY 0.2349420459565 (.leaf s382 s39)
    (.cutY 0.23507517534 (.leaf s382 s40) (.leaf s382 s41))))
    (.cutY 0.235607692874
    (.cutY 0.235341434107 (.leaf s382 s42)
    (.cutY 0.2354745634905 (.leaf s382 s43) (.leaf s382 s44)))
    (.cutY 0.2357408222575 (.leaf s382 s45)
    (.cutY 0.235873951641 (.leaf s382 s46)
    (.cutX 0.08989448366025
    (.cutY 0.23594051633275 (.leaf s383 s384)
    (.cutX 0.089861201314375
    (.cutY 0.235973798678625 (.leaf s385 s386) (.leaf s387 s388)) (.leaf s389 s390)))
    (.cutX 0.089927766006125
    (.cutY 0.235907233986875 (.leaf s391 s392) (.leaf s393 s394)) (.leaf s395 s396)))))))))
private def col22 : Grid :=
  (.cutY 0.2328119758205
    (.cutY 0.2312144232185
    (.cutY 0.2304156469175
    (.cutY 0.230016258767
    (.cutY 0.2298831293835 (.leaf s397 s1) (.leaf s397 s2))
    (.cutY 0.2301493881505 (.leaf s397 s3)
    (.cutY 0.230282517534 (.leaf s397 s4) (.leaf s397 s5))))
    (.cutY 0.230815035068
    (.cutY 0.230548776301 (.leaf s397 s6)
    (.cutY 0.2306819056845 (.leaf s397 s7) (.leaf s397 s8)))
    (.cutY 0.2309481644515 (.leaf s397 s9)
    (.cutY 0.231081293835 (.leaf s397 s10) (.leaf s397 s11)))))
    (.cutY 0.2320131995195
    (.cutY 0.231613811369
    (.cutY 0.231347552602 (.leaf s397 s12)
    (.cutY 0.2314806819855 (.leaf s397 s13) (.leaf s397 s14)))
    (.cutY 0.2317469407525 (.leaf s397 s15)
    (.cutY 0.231880070136 (.leaf s397 s16) (.leaf s397 s17))))
    (.cutY 0.23241258767
    (.cutY 0.232146328903 (.leaf s397 s18)
    (.cutY 0.2322794582865 (.leaf s397 s19) (.leaf s397 s20)))
    (.cutY 0.2325457170535 (.leaf s397 s21)
    (.cutY 0.232678846437 (.leaf s397 s22) (.leaf s397 s23))))))
    (.cutY 0.234276399039
    (.cutY 0.233477622738
    (.cutY 0.2330782345875
    (.cutY 0.232945105204 (.leaf s397 s24) (.leaf s397 s25))
    (.cutY 0.233211363971 (.leaf s397 s26)
    (.cutY 0.2333444933545 (.leaf s397 s27) (.leaf s397 s28))))
    (.cutY 0.2338770108885
    (.cutY 0.2336107521215 (.leaf s397 s29)
    (.cutY 0.233743881505 (.leaf s397 s30) (.leaf s397 s31)))
    (.cutY 0.234010140272 (.leaf s397 s32)
    (.cutY 0.2341432696555 (.leaf s397 s33) (.leaf s397 s34)))))
    (.cutY 0.23507517534
    (.cutY 0.2346757871895
    (.cutY 0.2344095284225 (.leaf s397 s35)
    (.cutY 0.234542657806 (.leaf s397 s36) (.leaf s397 s37)))
    (.cutY 0.234808916573 (.leaf s397 s38)
    (.cutY 0.2349420459565 (.leaf s397 s39) (.leaf s397 s40))))
    (.cutY 0.2354745634905
    (.cutY 0.2352083047235 (.leaf s397 s41)
    (.cutY 0.235341434107 (.leaf s397 s42) (.leaf s397 s43)))
    (.cutY 0.235607692874 (.leaf s397 s44)
    (.cutY 0.2357408222575 (.leaf s397 s45)
    (.cutX 0.09002761304375
    (.cutY 0.23580738694925 (.leaf s398 s399)
    (.cutX 0.089994330697875
    (.cutY 0.235840669295125 (.leaf s400 s401) (.leaf s402 s403)) (.leaf s404 s405)))
    (.cutX 0.090060895389625
    (.cutY 0.235774104603375 (.leaf s406 s407) (.leaf s408 s409)) (.leaf s410 s411)))))))))
private def col23 : Grid :=
  (.cutY 0.232678846437
    (.cutY 0.2312144232185
    (.cutY 0.2304156469175
    (.cutY 0.230016258767
    (.cutY 0.2298831293835 (.leaf s412 s1) (.leaf s412 s2))
    (.cutY 0.2301493881505 (.leaf s412 s3)
    (.cutY 0.230282517534 (.leaf s412 s4) (.leaf s412 s5))))
    (.cutY 0.230815035068
    (.cutY 0.230548776301 (.leaf s412 s6)
    (.cutY 0.2306819056845 (.leaf s412 s7) (.leaf s412 s8)))
    (.cutY 0.2309481644515 (.leaf s412 s9)
    (.cutY 0.231081293835 (.leaf s412 s10) (.leaf s412 s11)))))
    (.cutY 0.231880070136
    (.cutY 0.2314806819855
    (.cutY 0.231347552602 (.leaf s412 s12) (.leaf s412 s13))
    (.cutY 0.231613811369 (.leaf s412 s14)
    (.cutY 0.2317469407525 (.leaf s412 s15) (.leaf s412 s16))))
    (.cutY 0.2322794582865
    (.cutY 0.2320131995195 (.leaf s412 s17)
    (.cutY 0.232146328903 (.leaf s412 s18) (.leaf s412 s19)))
    (.cutY 0.23241258767 (.leaf s412 s20)
    (.cutY 0.2325457170535 (.leaf s412 s21) (.leaf s412 s22))))))
    (.cutY 0.2341432696555
    (.cutY 0.2333444933545
    (.cutY 0.232945105204
    (.cutY 0.2328119758205 (.leaf s412 s23) (.leaf s412 s24))
    (.cutY 0.2330782345875 (.leaf s412 s25)
    (.cutY 0.233211363971 (.leaf s412 s26) (.leaf s412 s27))))
    (.cutY 0.233743881505
    (.cutY 0.233477622738 (.leaf s412 s28)
    (.cutY 0.2336107521215 (.leaf s412 s29) (.leaf s412 s30)))
    (.cutY 0.2338770108885 (.leaf s412 s31)
    (.cutY 0.234010140272 (.leaf s412 s32) (.leaf s412 s33)))))
    (.cutY 0.2349420459565
    (.cutY 0.234542657806
    (.cutY 0.234276399039 (.leaf s412 s34)
    (.cutY 0.2344095284225 (.leaf s412 s35) (.leaf s412 s36)))
    (.cutY 0.2346757871895 (.leaf s412 s37)
    (.cutY 0.234808916573 (.leaf s412 s38) (.leaf s412 s39))))
    (.cutY 0.235341434107
    (.cutY 0.23507517534 (.leaf s412 s40)
    (.cutY 0.2352083047235 (.leaf s412 s41) (.leaf s412 s42)))
    (.cutY 0.2354745634905 (.leaf s412 s43)
    (.cutY 0.235607692874 (.leaf s412 s44)
    (.cutX 0.09016074242725
    (.cutY 0.23567425756575 (.leaf s413 s414)
    (.cutX 0.090127460081375
    (.cutY 0.235707539911625 (.leaf s415 s416) (.leaf s417 s418)) (.leaf s419 s420)))
    (.cutX 0.090194024773125
    (.cutY 0.235640975219875 (.leaf s421 s422) (.leaf s423 s424)) (.leaf s425 s426)))))))))
private def col24 : Grid :=
  (.cutY 0.232678846437
    (.cutY 0.2312144232185
    (.cutY 0.2304156469175
    (.cutY 0.230016258767
    (.cutY 0.2298831293835 (.leaf s427 s1) (.leaf s427 s2))
    (.cutY 0.2301493881505 (.leaf s427 s3)
    (.cutY 0.230282517534 (.leaf s427 s4) (.leaf s427 s5))))
    (.cutY 0.230815035068
    (.cutY 0.230548776301 (.leaf s427 s6)
    (.cutY 0.2306819056845 (.leaf s427 s7) (.leaf s427 s8)))
    (.cutY 0.2309481644515 (.leaf s427 s9)
    (.cutY 0.231081293835 (.leaf s427 s10) (.leaf s427 s11)))))
    (.cutY 0.231880070136
    (.cutY 0.2314806819855
    (.cutY 0.231347552602 (.leaf s427 s12) (.leaf s427 s13))
    (.cutY 0.231613811369 (.leaf s427 s14)
    (.cutY 0.2317469407525 (.leaf s427 s15) (.leaf s427 s16))))
    (.cutY 0.2322794582865
    (.cutY 0.2320131995195 (.leaf s427 s17)
    (.cutY 0.232146328903 (.leaf s427 s18) (.leaf s427 s19)))
    (.cutY 0.23241258767 (.leaf s427 s20)
    (.cutY 0.2325457170535 (.leaf s427 s21) (.leaf s427 s22))))))
    (.cutY 0.2341432696555
    (.cutY 0.2333444933545
    (.cutY 0.232945105204
    (.cutY 0.2328119758205 (.leaf s427 s23) (.leaf s427 s24))
    (.cutY 0.2330782345875 (.leaf s427 s25)
    (.cutY 0.233211363971 (.leaf s427 s26) (.leaf s427 s27))))
    (.cutY 0.233743881505
    (.cutY 0.233477622738 (.leaf s427 s28)
    (.cutY 0.2336107521215 (.leaf s427 s29) (.leaf s427 s30)))
    (.cutY 0.2338770108885 (.leaf s427 s31)
    (.cutY 0.234010140272 (.leaf s427 s32) (.leaf s427 s33)))))
    (.cutY 0.234808916573
    (.cutY 0.2344095284225
    (.cutY 0.234276399039 (.leaf s427 s34) (.leaf s427 s35))
    (.cutY 0.234542657806 (.leaf s427 s36)
    (.cutY 0.2346757871895 (.leaf s427 s37) (.leaf s427 s38))))
    (.cutY 0.2352083047235
    (.cutY 0.2349420459565 (.leaf s427 s39)
    (.cutY 0.23507517534 (.leaf s427 s40) (.leaf s427 s41)))
    (.cutY 0.235341434107 (.leaf s427 s42)
    (.cutY 0.2354745634905 (.leaf s427 s43)
    (.cutX 0.09029387181075
    (.cutY 0.23554112818225 (.leaf s428 s429)
    (.cutX 0.090260589464875
    (.cutY 0.235574410528125 (.leaf s430 s431) (.leaf s432 s433)) (.leaf s434 s435)))
    (.cutX 0.090327154156625
    (.cutY 0.235507845836375 (.leaf s436 s437) (.leaf s438 s439)) (.leaf s440 s441)))))))))
private def col25 : Grid :=
  (.cutY 0.2325457170535
    (.cutY 0.231081293835
    (.cutY 0.2304156469175
    (.cutY 0.230016258767
    (.cutY 0.2298831293835 (.leaf s442 s1) (.leaf s442 s2))
    (.cutY 0.2301493881505 (.leaf s442 s3)
    (.cutY 0.230282517534 (.leaf s442 s4) (.leaf s442 s5))))
    (.cutY 0.2306819056845
    (.cutY 0.230548776301 (.leaf s442 s6) (.leaf s442 s7))
    (.cutY 0.230815035068 (.leaf s442 s8)
    (.cutY 0.2309481644515 (.leaf s442 s9) (.leaf s442 s10)))))
    (.cutY 0.2317469407525
    (.cutY 0.231347552602
    (.cutY 0.2312144232185 (.leaf s442 s11) (.leaf s442 s12))
    (.cutY 0.2314806819855 (.leaf s442 s13)
    (.cutY 0.231613811369 (.leaf s442 s14) (.leaf s442 s15))))
    (.cutY 0.232146328903
    (.cutY 0.231880070136 (.leaf s442 s16)
    (.cutY 0.2320131995195 (.leaf s442 s17) (.leaf s442 s18)))
    (.cutY 0.2322794582865 (.leaf s442 s19)
    (.cutY 0.23241258767 (.leaf s442 s20) (.leaf s442 s21))))))
    (.cutY 0.234010140272
    (.cutY 0.233211363971
    (.cutY 0.2328119758205
    (.cutY 0.232678846437 (.leaf s442 s22) (.leaf s442 s23))
    (.cutY 0.232945105204 (.leaf s442 s24)
    (.cutY 0.2330782345875 (.leaf s442 s25) (.leaf s442 s26))))
    (.cutY 0.2336107521215
    (.cutY 0.2333444933545 (.leaf s442 s27)
    (.cutY 0.233477622738 (.leaf s442 s28) (.leaf s442 s29)))
    (.cutY 0.233743881505 (.leaf s442 s30)
    (.cutY 0.2338770108885 (.leaf s442 s31) (.leaf s442 s32)))))
    (.cutY 0.2346757871895
    (.cutY 0.234276399039
    (.cutY 0.2341432696555 (.leaf s442 s33) (.leaf s442 s34))
    (.cutY 0.2344095284225 (.leaf s442 s35)
    (.cutY 0.234542657806 (.leaf s442 s36) (.leaf s442 s37))))
    (.cutY 0.23507517534
    (.cutY 0.234808916573 (.leaf s442 s38)
    (.cutY 0.2349420459565 (.leaf s442 s39) (.leaf s442 s40)))
    (.cutY 0.2352083047235 (.leaf s442 s41)
    (.cutY 0.235341434107 (.leaf s442 s42)
    (.cutX 0.09042700119425
    (.cutY 0.23540799879875 (.leaf s443 s444)
    (.cutX 0.090393718848375
    (.cutY 0.235441281144625 (.leaf s445 s446) (.leaf s447 s448)) (.leaf s449 s450)))
    (.cutX 0.090460283540125
    (.cutY 0.235374716452875 (.leaf s451 s452) (.leaf s453 s454)) (.leaf s455 s456)))))))))
private def col26 : Grid :=
  (.cutY 0.2325457170535
    (.cutY 0.231081293835
    (.cutY 0.2304156469175
    (.cutY 0.230016258767
    (.cutY 0.2298831293835 (.leaf s457 s1) (.leaf s457 s2))
    (.cutY 0.2301493881505 (.leaf s457 s3)
    (.cutY 0.230282517534 (.leaf s457 s4) (.leaf s457 s5))))
    (.cutY 0.2306819056845
    (.cutY 0.230548776301 (.leaf s457 s6) (.leaf s457 s7))
    (.cutY 0.230815035068 (.leaf s457 s8)
    (.cutY 0.2309481644515 (.leaf s457 s9) (.leaf s457 s10)))))
    (.cutY 0.2317469407525
    (.cutY 0.231347552602
    (.cutY 0.2312144232185 (.leaf s457 s11) (.leaf s457 s12))
    (.cutY 0.2314806819855 (.leaf s457 s13)
    (.cutY 0.231613811369 (.leaf s457 s14) (.leaf s457 s15))))
    (.cutY 0.232146328903
    (.cutY 0.231880070136 (.leaf s457 s16)
    (.cutY 0.2320131995195 (.leaf s457 s17) (.leaf s457 s18)))
    (.cutY 0.2322794582865 (.leaf s457 s19)
    (.cutY 0.23241258767 (.leaf s457 s20) (.leaf s457 s21))))))
    (.cutY 0.2338770108885
    (.cutY 0.233211363971
    (.cutY 0.2328119758205
    (.cutY 0.232678846437 (.leaf s457 s22) (.leaf s457 s23))
    (.cutY 0.232945105204 (.leaf s457 s24)
    (.cutY 0.2330782345875 (.leaf s457 s25) (.leaf s457 s26))))
    (.cutY 0.233477622738
    (.cutY 0.2333444933545 (.leaf s457 s27) (.leaf s457 s28))
    (.cutY 0.2336107521215 (.leaf s457 s29)
    (.cutY 0.233743881505 (.leaf s457 s30) (.leaf s457 s31)))))
    (.cutY 0.234542657806
    (.cutY 0.2341432696555
    (.cutY 0.234010140272 (.leaf s457 s32) (.leaf s457 s33))
    (.cutY 0.234276399039 (.leaf s457 s34)
    (.cutY 0.2344095284225 (.leaf s457 s35) (.leaf s457 s36))))
    (.cutY 0.2349420459565
    (.cutY 0.2346757871895 (.leaf s457 s37)
    (.cutY 0.234808916573 (.leaf s457 s38) (.leaf s457 s39)))
    (.cutY 0.23507517534 (.leaf s457 s40)
    (.cutY 0.2352083047235 (.leaf s457 s41)
    (.cutX 0.09056013057775
    (.cutY 0.23527486941525 (.leaf s458 s459)
    (.cutX 0.090526848231875
    (.cutY 0.235308151761125 (.leaf s460 s461) (.leaf s462 s463)) (.leaf s464 s465)))
    (.cutX 0.090593412923625
    (.cutY 0.235241587069375 (.leaf s466 s467) (.leaf s468 s469)) (.leaf s470 s471)))))))))
private def col27 : Grid :=
  (.cutY 0.23241258767
    (.cutY 0.231081293835
    (.cutY 0.2304156469175
    (.cutY 0.230016258767
    (.cutY 0.2298831293835 (.leaf s472 s1) (.leaf s472 s2))
    (.cutY 0.2301493881505 (.leaf s472 s3)
    (.cutY 0.230282517534 (.leaf s472 s4) (.leaf s472 s5))))
    (.cutY 0.2306819056845
    (.cutY 0.230548776301 (.leaf s472 s6) (.leaf s472 s7))
    (.cutY 0.230815035068 (.leaf s472 s8)
    (.cutY 0.2309481644515 (.leaf s472 s9) (.leaf s472 s10)))))
    (.cutY 0.2317469407525
    (.cutY 0.231347552602
    (.cutY 0.2312144232185 (.leaf s472 s11) (.leaf s472 s12))
    (.cutY 0.2314806819855 (.leaf s472 s13)
    (.cutY 0.231613811369 (.leaf s472 s14) (.leaf s472 s15))))
    (.cutY 0.2320131995195
    (.cutY 0.231880070136 (.leaf s472 s16) (.leaf s472 s17))
    (.cutY 0.232146328903 (.leaf s472 s18)
    (.cutY 0.2322794582865 (.leaf s472 s19) (.leaf s472 s20))))))
    (.cutY 0.233743881505
    (.cutY 0.2330782345875
    (.cutY 0.232678846437
    (.cutY 0.2325457170535 (.leaf s472 s21) (.leaf s472 s22))
    (.cutY 0.2328119758205 (.leaf s472 s23)
    (.cutY 0.232945105204 (.leaf s472 s24) (.leaf s472 s25))))
    (.cutY 0.2333444933545
    (.cutY 0.233211363971 (.leaf s472 s26) (.leaf s472 s27))
    (.cutY 0.233477622738 (.leaf s472 s28)
    (.cutY 0.2336107521215 (.leaf s472 s29) (.leaf s472 s30)))))
    (.cutY 0.2344095284225
    (.cutY 0.234010140272
    (.cutY 0.2338770108885 (.leaf s472 s31) (.leaf s472 s32))
    (.cutY 0.2341432696555 (.leaf s472 s33)
    (.cutY 0.234276399039 (.leaf s472 s34) (.leaf s472 s35))))
    (.cutY 0.234808916573
    (.cutY 0.234542657806 (.leaf s472 s36)
    (.cutY 0.2346757871895 (.leaf s472 s37) (.leaf s472 s38)))
    (.cutY 0.2349420459565 (.leaf s472 s39)
    (.cutY 0.23507517534 (.leaf s472 s40)
    (.cutX 0.09069325996125
    (.cutY 0.23514174003175 (.leaf s473 s474)
    (.cutX 0.090659977615375
    (.cutY 0.235175022377625 (.leaf s475 s476) (.leaf s477 s478)) (.leaf s479 s480)))
    (.cutX 0.090726542307125
    (.cutY 0.235108457685875 (.leaf s481 s482) (.leaf s483 s484)) (.leaf s485 s486)))))))))
private def col28 : Grid :=
  (.cutY 0.23241258767
    (.cutY 0.231081293835
    (.cutY 0.2304156469175
    (.cutY 0.230016258767
    (.cutY 0.2298831293835 (.leaf s487 s1) (.leaf s487 s2))
    (.cutY 0.2301493881505 (.leaf s487 s3)
    (.cutY 0.230282517534 (.leaf s487 s4) (.leaf s487 s5))))
    (.cutY 0.2306819056845
    (.cutY 0.230548776301 (.leaf s487 s6) (.leaf s487 s7))
    (.cutY 0.230815035068 (.leaf s487 s8)
    (.cutY 0.2309481644515 (.leaf s487 s9) (.leaf s487 s10)))))
    (.cutY 0.2317469407525
    (.cutY 0.231347552602
    (.cutY 0.2312144232185 (.leaf s487 s11) (.leaf s487 s12))
    (.cutY 0.2314806819855 (.leaf s487 s13)
    (.cutY 0.231613811369 (.leaf s487 s14) (.leaf s487 s15))))
    (.cutY 0.2320131995195
    (.cutY 0.231880070136 (.leaf s487 s16) (.leaf s487 s17))
    (.cutY 0.232146328903 (.leaf s487 s18)
    (.cutY 0.2322794582865 (.leaf s487 s19) (.leaf s487 s20))))))
    (.cutY 0.233743881505
    (.cutY 0.2330782345875
    (.cutY 0.232678846437
    (.cutY 0.2325457170535 (.leaf s487 s21) (.leaf s487 s22))
    (.cutY 0.2328119758205 (.leaf s487 s23)
    (.cutY 0.232945105204 (.leaf s487 s24) (.leaf s487 s25))))
    (.cutY 0.2333444933545
    (.cutY 0.233211363971 (.leaf s487 s26) (.leaf s487 s27))
    (.cutY 0.233477622738 (.leaf s487 s28)
    (.cutY 0.2336107521215 (.leaf s487 s29) (.leaf s487 s30)))))
    (.cutY 0.2344095284225
    (.cutY 0.234010140272
    (.cutY 0.2338770108885 (.leaf s487 s31) (.leaf s487 s32))
    (.cutY 0.2341432696555 (.leaf s487 s33)
    (.cutY 0.234276399039 (.leaf s487 s34) (.leaf s487 s35))))
    (.cutY 0.2346757871895
    (.cutY 0.234542657806 (.leaf s487 s36) (.leaf s487 s37))
    (.cutY 0.234808916573 (.leaf s487 s38)
    (.cutY 0.2349420459565 (.leaf s487 s39)
    (.cutX 0.09082638934475
    (.cutY 0.23500861064825 (.leaf s488 s489)
    (.cutX 0.090793106998875
    (.cutY 0.235041892994125 (.leaf s490 s491) (.leaf s492 s493)) (.leaf s494 s495)))
    (.cutX 0.090859671690625
    (.cutY 0.234975328302375 (.leaf s496 s497) (.leaf s498 s499)) (.leaf s500 s501)))))))))
private def col29 : Grid :=
  (.cutY 0.2322794582865
    (.cutY 0.2309481644515
    (.cutY 0.230282517534
    (.cutY 0.230016258767
    (.cutY 0.2298831293835 (.leaf s502 s1) (.leaf s502 s2))
    (.cutY 0.2301493881505 (.leaf s502 s3) (.leaf s502 s4)))
    (.cutY 0.230548776301
    (.cutY 0.2304156469175 (.leaf s502 s5) (.leaf s502 s6))
    (.cutY 0.2306819056845 (.leaf s502 s7)
    (.cutY 0.230815035068 (.leaf s502 s8) (.leaf s502 s9)))))
    (.cutY 0.231613811369
    (.cutY 0.2312144232185
    (.cutY 0.231081293835 (.leaf s502 s10) (.leaf s502 s11))
    (.cutY 0.231347552602 (.leaf s502 s12)
    (.cutY 0.2314806819855 (.leaf s502 s13) (.leaf s502 s14))))
    (.cutY 0.231880070136
    (.cutY 0.2317469407525 (.leaf s502 s15) (.leaf s502 s16))
    (.cutY 0.2320131995195 (.leaf s502 s17)
    (.cutY 0.232146328903 (.leaf s502 s18) (.leaf s502 s19))))))
    (.cutY 0.2336107521215
    (.cutY 0.232945105204
    (.cutY 0.2325457170535
    (.cutY 0.23241258767 (.leaf s502 s20) (.leaf s502 s21))
    (.cutY 0.232678846437 (.leaf s502 s22)
    (.cutY 0.2328119758205 (.leaf s502 s23) (.leaf s502 s24))))
    (.cutY 0.233211363971
    (.cutY 0.2330782345875 (.leaf s502 s25) (.leaf s502 s26))
    (.cutY 0.2333444933545 (.leaf s502 s27)
    (.cutY 0.233477622738 (.leaf s502 s28) (.leaf s502 s29)))))
    (.cutY 0.234276399039
    (.cutY 0.2338770108885
    (.cutY 0.233743881505 (.leaf s502 s30) (.leaf s502 s31))
    (.cutY 0.234010140272 (.leaf s502 s32)
    (.cutY 0.2341432696555 (.leaf s502 s33) (.leaf s502 s34))))
    (.cutY 0.234542657806
    (.cutY 0.2344095284225 (.leaf s502 s35) (.leaf s502 s36))
    (.cutY 0.2346757871895 (.leaf s502 s37)
    (.cutY 0.234808916573 (.leaf s502 s38)
    (.cutX 0.09095951872825
    (.cutY 0.23487548126475 (.leaf s503 s504)
    (.cutX 0.090926236382375
    (.cutY 0.234908763610625 (.leaf s505 s506) (.leaf s507 s508)) (.leaf s509 s510)))
    (.cutX 0.090992801074125
    (.cutY 0.234842198918875 (.leaf s511 s512) (.leaf s513 s514)) (.leaf s515 s516)))))))))
private def col30 : Grid :=
  (.cutY 0.2322794582865
    (.cutY 0.2309481644515
    (.cutY 0.230282517534
    (.cutY 0.230016258767
    (.cutY 0.2298831293835 (.leaf s517 s1) (.leaf s517 s2))
    (.cutY 0.2301493881505 (.leaf s517 s3) (.leaf s517 s4)))
    (.cutY 0.230548776301
    (.cutY 0.2304156469175 (.leaf s517 s5) (.leaf s517 s6))
    (.cutY 0.2306819056845 (.leaf s517 s7)
    (.cutY 0.230815035068 (.leaf s517 s8) (.leaf s517 s9)))))
    (.cutY 0.231613811369
    (.cutY 0.2312144232185
    (.cutY 0.231081293835 (.leaf s517 s10) (.leaf s517 s11))
    (.cutY 0.231347552602 (.leaf s517 s12)
    (.cutY 0.2314806819855 (.leaf s517 s13) (.leaf s517 s14))))
    (.cutY 0.231880070136
    (.cutY 0.2317469407525 (.leaf s517 s15) (.leaf s517 s16))
    (.cutY 0.2320131995195 (.leaf s517 s17)
    (.cutY 0.232146328903 (.leaf s517 s18) (.leaf s517 s19))))))
    (.cutY 0.233477622738
    (.cutY 0.2328119758205
    (.cutY 0.2325457170535
    (.cutY 0.23241258767 (.leaf s517 s20) (.leaf s517 s21))
    (.cutY 0.232678846437 (.leaf s517 s22) (.leaf s517 s23)))
    (.cutY 0.2330782345875
    (.cutY 0.232945105204 (.leaf s517 s24) (.leaf s517 s25))
    (.cutY 0.233211363971 (.leaf s517 s26)
    (.cutY 0.2333444933545 (.leaf s517 s27) (.leaf s517 s28)))))
    (.cutY 0.2341432696555
    (.cutY 0.233743881505
    (.cutY 0.2336107521215 (.leaf s517 s29) (.leaf s517 s30))
    (.cutY 0.2338770108885 (.leaf s517 s31)
    (.cutY 0.234010140272 (.leaf s517 s32) (.leaf s517 s33))))
    (.cutY 0.2344095284225
    (.cutY 0.234276399039 (.leaf s517 s34) (.leaf s517 s35))
    (.cutY 0.234542657806 (.leaf s517 s36)
    (.cutY 0.2346757871895 (.leaf s517 s37)
    (.cutX 0.09109264811175
    (.cutY 0.23474235188125 (.leaf s518 s519)
    (.cutX 0.091059365765875
    (.cutY 0.234775634227125 (.leaf s520 s521) (.leaf s522 s523)) (.leaf s524 s525)))
    (.cutX 0.091125930457625
    (.cutY 0.234709069535375 (.leaf s526 s527) (.leaf s528 s529)) (.leaf s530 s531)))))))))
private def col31 : Grid :=
  (.cutY 0.232146328903
    (.cutY 0.2309481644515
    (.cutY 0.230282517534
    (.cutY 0.230016258767
    (.cutY 0.2298831293835 (.leaf s532 s1) (.leaf s532 s2))
    (.cutY 0.2301493881505 (.leaf s532 s3) (.leaf s532 s4)))
    (.cutY 0.230548776301
    (.cutY 0.2304156469175 (.leaf s532 s5) (.leaf s532 s6))
    (.cutY 0.2306819056845 (.leaf s532 s7)
    (.cutY 0.230815035068 (.leaf s532 s8) (.leaf s532 s9)))))
    (.cutY 0.2314806819855
    (.cutY 0.2312144232185
    (.cutY 0.231081293835 (.leaf s532 s10) (.leaf s532 s11))
    (.cutY 0.231347552602 (.leaf s532 s12) (.leaf s532 s13)))
    (.cutY 0.2317469407525
    (.cutY 0.231613811369 (.leaf s532 s14) (.leaf s532 s15))
    (.cutY 0.231880070136 (.leaf s532 s16)
    (.cutY 0.2320131995195 (.leaf s532 s17) (.leaf s532 s18))))))
    (.cutY 0.2333444933545
    (.cutY 0.232678846437
    (.cutY 0.23241258767
    (.cutY 0.2322794582865 (.leaf s532 s19) (.leaf s532 s20))
    (.cutY 0.2325457170535 (.leaf s532 s21) (.leaf s532 s22)))
    (.cutY 0.232945105204
    (.cutY 0.2328119758205 (.leaf s532 s23) (.leaf s532 s24))
    (.cutY 0.2330782345875 (.leaf s532 s25)
    (.cutY 0.233211363971 (.leaf s532 s26) (.leaf s532 s27)))))
    (.cutY 0.234010140272
    (.cutY 0.2336107521215
    (.cutY 0.233477622738 (.leaf s532 s28) (.leaf s532 s29))
    (.cutY 0.233743881505 (.leaf s532 s30)
    (.cutY 0.2338770108885 (.leaf s532 s31) (.leaf s532 s32))))
    (.cutY 0.234276399039
    (.cutY 0.2341432696555 (.leaf s532 s33) (.leaf s532 s34))
    (.cutY 0.2344095284225 (.leaf s532 s35)
    (.cutY 0.234542657806 (.leaf s532 s36)
    (.cutX 0.09122577749525
    (.cutY 0.23460922249775 (.leaf s533 s534)
    (.cutX 0.091192495149375
    (.cutY 0.234642504843625 (.leaf s535 s536) (.leaf s537 s538)) (.leaf s539 s540)))
    (.cutX 0.091259059841125
    (.cutY 0.234575940151875 (.leaf s541 s542) (.leaf s543 s544)) (.leaf s545 s546)))))))))
private def col32 : Grid :=
  (.cutY 0.232146328903
    (.cutY 0.2309481644515
    (.cutY 0.230282517534
    (.cutY 0.230016258767
    (.cutY 0.2298831293835 (.leaf s547 s1) (.leaf s547 s2))
    (.cutY 0.2301493881505 (.leaf s547 s3) (.leaf s547 s4)))
    (.cutY 0.230548776301
    (.cutY 0.2304156469175 (.leaf s547 s5) (.leaf s547 s6))
    (.cutY 0.2306819056845 (.leaf s547 s7)
    (.cutY 0.230815035068 (.leaf s547 s8) (.leaf s547 s9)))))
    (.cutY 0.2314806819855
    (.cutY 0.2312144232185
    (.cutY 0.231081293835 (.leaf s547 s10) (.leaf s547 s11))
    (.cutY 0.231347552602 (.leaf s547 s12) (.leaf s547 s13)))
    (.cutY 0.2317469407525
    (.cutY 0.231613811369 (.leaf s547 s14) (.leaf s547 s15))
    (.cutY 0.231880070136 (.leaf s547 s16)
    (.cutY 0.2320131995195 (.leaf s547 s17) (.leaf s547 s18))))))
    (.cutY 0.2333444933545
    (.cutY 0.232678846437
    (.cutY 0.23241258767
    (.cutY 0.2322794582865 (.leaf s547 s19) (.leaf s547 s20))
    (.cutY 0.2325457170535 (.leaf s547 s21) (.leaf s547 s22)))
    (.cutY 0.232945105204
    (.cutY 0.2328119758205 (.leaf s547 s23) (.leaf s547 s24))
    (.cutY 0.2330782345875 (.leaf s547 s25)
    (.cutY 0.233211363971 (.leaf s547 s26) (.leaf s547 s27)))))
    (.cutY 0.2338770108885
    (.cutY 0.2336107521215
    (.cutY 0.233477622738 (.leaf s547 s28) (.leaf s547 s29))
    (.cutY 0.233743881505 (.leaf s547 s30) (.leaf s547 s31)))
    (.cutY 0.2341432696555
    (.cutY 0.234010140272 (.leaf s547 s32) (.leaf s547 s33))
    (.cutY 0.234276399039 (.leaf s547 s34)
    (.cutY 0.2344095284225 (.leaf s547 s35)
    (.cutX 0.09135890687875
    (.cutY 0.23447609311425 (.leaf s548 s549)
    (.cutX 0.091325624532875
    (.cutY 0.234509375460125 (.leaf s550 s551) (.leaf s552 s553)) (.leaf s554 s555)))
    (.cutX 0.091392189224625
    (.cutY 0.234442810768375 (.leaf s556 s557) (.leaf s558 s559)) (.leaf s560 s561)))))))))
private def col33 : Grid :=
  (.cutY 0.2320131995195
    (.cutY 0.230815035068
    (.cutY 0.230282517534
    (.cutY 0.230016258767
    (.cutY 0.2298831293835 (.leaf s562 s1) (.leaf s562 s2))
    (.cutY 0.2301493881505 (.leaf s562 s3) (.leaf s562 s4)))
    (.cutY 0.230548776301
    (.cutY 0.2304156469175 (.leaf s562 s5) (.leaf s562 s6))
    (.cutY 0.2306819056845 (.leaf s562 s7) (.leaf s562 s8))))
    (.cutY 0.231347552602
    (.cutY 0.231081293835
    (.cutY 0.2309481644515 (.leaf s562 s9) (.leaf s562 s10))
    (.cutY 0.2312144232185 (.leaf s562 s11) (.leaf s562 s12)))
    (.cutY 0.231613811369
    (.cutY 0.2314806819855 (.leaf s562 s13) (.leaf s562 s14))
    (.cutY 0.2317469407525 (.leaf s562 s15)
    (.cutY 0.231880070136 (.leaf s562 s16) (.leaf s562 s17))))))
    (.cutY 0.233211363971
    (.cutY 0.2325457170535
    (.cutY 0.2322794582865
    (.cutY 0.232146328903 (.leaf s562 s18) (.leaf s562 s19))
    (.cutY 0.23241258767 (.leaf s562 s20) (.leaf s562 s21)))
    (.cutY 0.2328119758205
    (.cutY 0.232678846437 (.leaf s562 s22) (.leaf s562 s23))
    (.cutY 0.232945105204 (.leaf s562 s24)
    (.cutY 0.2330782345875 (.leaf s562 s25) (.leaf s562 s26)))))
    (.cutY 0.233743881505
    (.cutY 0.233477622738
    (.cutY 0.2333444933545 (.leaf s562 s27) (.leaf s562 s28))
    (.cutY 0.2336107521215 (.leaf s562 s29) (.leaf s562 s30)))
    (.cutY 0.234010140272
    (.cutY 0.2338770108885 (.leaf s562 s31) (.leaf s562 s32))
    (.cutY 0.2341432696555 (.leaf s562 s33)
    (.cutY 0.234276399039 (.leaf s562 s34)
    (.cutX 0.09149203626225
    (.cutY 0.23434296373075 (.leaf s563 s564)
    (.cutX 0.091458753916375
    (.cutY 0.234376246076625 (.leaf s565 s566) (.leaf s567 s568)) (.leaf s569 s570)))
    (.cutX 0.091525318608125
    (.cutY 0.234309681384875 (.leaf s571 s572) (.leaf s573 s574)) (.leaf s575 s576)))))))))
private def col34 : Grid :=
  (.cutY 0.2320131995195
    (.cutY 0.230815035068
    (.cutY 0.230282517534
    (.cutY 0.230016258767
    (.cutY 0.2298831293835 (.leaf s577 s1) (.leaf s577 s2))
    (.cutY 0.2301493881505 (.leaf s577 s3) (.leaf s577 s4)))
    (.cutY 0.230548776301
    (.cutY 0.2304156469175 (.leaf s577 s5) (.leaf s577 s6))
    (.cutY 0.2306819056845 (.leaf s577 s7) (.leaf s577 s8))))
    (.cutY 0.231347552602
    (.cutY 0.231081293835
    (.cutY 0.2309481644515 (.leaf s577 s9) (.leaf s577 s10))
    (.cutY 0.2312144232185 (.leaf s577 s11) (.leaf s577 s12)))
    (.cutY 0.231613811369
    (.cutY 0.2314806819855 (.leaf s577 s13) (.leaf s577 s14))
    (.cutY 0.2317469407525 (.leaf s577 s15)
    (.cutY 0.231880070136 (.leaf s577 s16) (.leaf s577 s17))))))
    (.cutY 0.2330782345875
    (.cutY 0.2325457170535
    (.cutY 0.2322794582865
    (.cutY 0.232146328903 (.leaf s577 s18) (.leaf s577 s19))
    (.cutY 0.23241258767 (.leaf s577 s20) (.leaf s577 s21)))
    (.cutY 0.2328119758205
    (.cutY 0.232678846437 (.leaf s577 s22) (.leaf s577 s23))
    (.cutY 0.232945105204 (.leaf s577 s24) (.leaf s577 s25))))
    (.cutY 0.2336107521215
    (.cutY 0.2333444933545
    (.cutY 0.233211363971 (.leaf s577 s26) (.leaf s577 s27))
    (.cutY 0.233477622738 (.leaf s577 s28) (.leaf s577 s29)))
    (.cutY 0.2338770108885
    (.cutY 0.233743881505 (.leaf s577 s30) (.leaf s577 s31))
    (.cutY 0.234010140272 (.leaf s577 s32)
    (.cutY 0.2341432696555 (.leaf s577 s33)
    (.cutX 0.09162516564575
    (.cutY 0.23420983434725 (.leaf s578 s579)
    (.cutX 0.091591883299875
    (.cutY 0.234243116693125 (.leaf s580 s581) (.leaf s582 s583)) (.leaf s584 s585)))
    (.cutX 0.091658447991625
    (.cutY 0.234176552001375 (.leaf s586 s587) (.leaf s588 s589)) (.leaf s590 s591)))))))))
private def col35 : Grid :=
  (.cutY 0.231880070136
    (.cutY 0.230815035068
    (.cutY 0.230282517534
    (.cutY 0.230016258767
    (.cutY 0.2298831293835 (.leaf s592 s1) (.leaf s592 s2))
    (.cutY 0.2301493881505 (.leaf s592 s3) (.leaf s592 s4)))
    (.cutY 0.230548776301
    (.cutY 0.2304156469175 (.leaf s592 s5) (.leaf s592 s6))
    (.cutY 0.2306819056845 (.leaf s592 s7) (.leaf s592 s8))))
    (.cutY 0.231347552602
    (.cutY 0.231081293835
    (.cutY 0.2309481644515 (.leaf s592 s9) (.leaf s592 s10))
    (.cutY 0.2312144232185 (.leaf s592 s11) (.leaf s592 s12)))
    (.cutY 0.231613811369
    (.cutY 0.2314806819855 (.leaf s592 s13) (.leaf s592 s14))
    (.cutY 0.2317469407525 (.leaf s592 s15) (.leaf s592 s16)))))
    (.cutY 0.232945105204
    (.cutY 0.23241258767
    (.cutY 0.232146328903
    (.cutY 0.2320131995195 (.leaf s592 s17) (.leaf s592 s18))
    (.cutY 0.2322794582865 (.leaf s592 s19) (.leaf s592 s20)))
    (.cutY 0.232678846437
    (.cutY 0.2325457170535 (.leaf s592 s21) (.leaf s592 s22))
    (.cutY 0.2328119758205 (.leaf s592 s23) (.leaf s592 s24))))
    (.cutY 0.233477622738
    (.cutY 0.233211363971
    (.cutY 0.2330782345875 (.leaf s592 s25) (.leaf s592 s26))
    (.cutY 0.2333444933545 (.leaf s592 s27) (.leaf s592 s28)))
    (.cutY 0.233743881505
    (.cutY 0.2336107521215 (.leaf s592 s29) (.leaf s592 s30))
    (.cutY 0.2338770108885 (.leaf s592 s31)
    (.cutY 0.234010140272 (.leaf s592 s32)
    (.cutX 0.09175829502925
    (.cutY 0.23407670496375 (.leaf s593 s594)
    (.cutX 0.091725012683375
    (.cutY 0.234109987309625 (.leaf s595 s596) (.leaf s597 s598)) (.leaf s599 s600)))
    (.cutX 0.091791577375125
    (.cutY 0.234043422617875 (.leaf s601 s602) (.leaf s603 s604)) (.leaf s605 s606)))))))))
private def col36 : Grid :=
  (.cutY 0.231880070136
    (.cutY 0.230815035068
    (.cutY 0.230282517534
    (.cutY 0.230016258767
    (.cutY 0.2298831293835 (.leaf s607 s1) (.leaf s607 s2))
    (.cutY 0.2301493881505 (.leaf s607 s3) (.leaf s607 s4)))
    (.cutY 0.230548776301
    (.cutY 0.2304156469175 (.leaf s607 s5) (.leaf s607 s6))
    (.cutY 0.2306819056845 (.leaf s607 s7) (.leaf s607 s8))))
    (.cutY 0.231347552602
    (.cutY 0.231081293835
    (.cutY 0.2309481644515 (.leaf s607 s9) (.leaf s607 s10))
    (.cutY 0.2312144232185 (.leaf s607 s11) (.leaf s607 s12)))
    (.cutY 0.231613811369
    (.cutY 0.2314806819855 (.leaf s607 s13) (.leaf s607 s14))
    (.cutY 0.2317469407525 (.leaf s607 s15) (.leaf s607 s16)))))
    (.cutY 0.232945105204
    (.cutY 0.23241258767
    (.cutY 0.232146328903
    (.cutY 0.2320131995195 (.leaf s607 s17) (.leaf s607 s18))
    (.cutY 0.2322794582865 (.leaf s607 s19) (.leaf s607 s20)))
    (.cutY 0.232678846437
    (.cutY 0.2325457170535 (.leaf s607 s21) (.leaf s607 s22))
    (.cutY 0.2328119758205 (.leaf s607 s23) (.leaf s607 s24))))
    (.cutY 0.233477622738
    (.cutY 0.233211363971
    (.cutY 0.2330782345875 (.leaf s607 s25) (.leaf s607 s26))
    (.cutY 0.2333444933545 (.leaf s607 s27) (.leaf s607 s28)))
    (.cutY 0.233743881505
    (.cutY 0.2336107521215 (.leaf s607 s29) (.leaf s607 s30))
    (.cutY 0.2338770108885 (.leaf s607 s31)
    (.cutX 0.09189142441275
    (.cutY 0.23394357558025 (.leaf s608 s609)
    (.cutX 0.091858142066875
    (.cutY 0.233976857926125 (.leaf s610 s611) (.leaf s612 s613)) (.leaf s614 s615)))
    (.cutX 0.091924706758625
    (.cutY 0.233910293234375 (.leaf s616 s617) (.leaf s618 s619)) (.leaf s620 s621))))))))
private def col37 : Grid :=
  (.cutY 0.2317469407525
    (.cutY 0.2306819056845
    (.cutY 0.2301493881505
    (.cutY 0.2298831293835 (.leaf s622 s1)
    (.cutY 0.230016258767 (.leaf s622 s2) (.leaf s622 s3)))
    (.cutY 0.2304156469175
    (.cutY 0.230282517534 (.leaf s622 s4) (.leaf s622 s5))
    (.cutY 0.230548776301 (.leaf s622 s6) (.leaf s622 s7))))
    (.cutY 0.2312144232185
    (.cutY 0.2309481644515
    (.cutY 0.230815035068 (.leaf s622 s8) (.leaf s622 s9))
    (.cutY 0.231081293835 (.leaf s622 s10) (.leaf s622 s11)))
    (.cutY 0.2314806819855
    (.cutY 0.231347552602 (.leaf s622 s12) (.leaf s622 s13))
    (.cutY 0.231613811369 (.leaf s622 s14) (.leaf s622 s15)))))
    (.cutY 0.2328119758205
    (.cutY 0.2322794582865
    (.cutY 0.2320131995195
    (.cutY 0.231880070136 (.leaf s622 s16) (.leaf s622 s17))
    (.cutY 0.232146328903 (.leaf s622 s18) (.leaf s622 s19)))
    (.cutY 0.2325457170535
    (.cutY 0.23241258767 (.leaf s622 s20) (.leaf s622 s21))
    (.cutY 0.232678846437 (.leaf s622 s22) (.leaf s622 s23))))
    (.cutY 0.2333444933545
    (.cutY 0.2330782345875
    (.cutY 0.232945105204 (.leaf s622 s24) (.leaf s622 s25))
    (.cutY 0.233211363971 (.leaf s622 s26) (.leaf s622 s27)))
    (.cutY 0.2336107521215
    (.cutY 0.233477622738 (.leaf s622 s28) (.leaf s622 s29))
    (.cutY 0.233743881505 (.leaf s622 s30)
    (.cutX 0.09202455379625
    (.cutY 0.23381044619675 (.leaf s623 s624)
    (.cutX 0.091991271450375
    (.cutY 0.233843728542625 (.leaf s625 s626) (.leaf s627 s628)) (.leaf s629 s630)))
    (.cutX 0.092057836142125
    (.cutY 0.233777163850875 (.leaf s631 s632) (.leaf s633 s634)) (.leaf s635 s636))))))))
private def col38 : Grid :=
  (.cutY 0.2317469407525
    (.cutY 0.2306819056845
    (.cutY 0.2301493881505
    (.cutY 0.2298831293835 (.leaf s637 s1)
    (.cutY 0.230016258767 (.leaf s637 s2) (.leaf s637 s3)))
    (.cutY 0.2304156469175
    (.cutY 0.230282517534 (.leaf s637 s4) (.leaf s637 s5))
    (.cutY 0.230548776301 (.leaf s637 s6) (.leaf s637 s7))))
    (.cutY 0.2312144232185
    (.cutY 0.2309481644515
    (.cutY 0.230815035068 (.leaf s637 s8) (.leaf s637 s9))
    (.cutY 0.231081293835 (.leaf s637 s10) (.leaf s637 s11)))
    (.cutY 0.2314806819855
    (.cutY 0.231347552602 (.leaf s637 s12) (.leaf s637 s13))
    (.cutY 0.231613811369 (.leaf s637 s14) (.leaf s637 s15)))))
    (.cutY 0.232678846437
    (.cutY 0.232146328903
    (.cutY 0.231880070136 (.leaf s637 s16)
    (.cutY 0.2320131995195 (.leaf s637 s17) (.leaf s637 s18)))
    (.cutY 0.23241258767
    (.cutY 0.2322794582865 (.leaf s637 s19) (.leaf s637 s20))
    (.cutY 0.2325457170535 (.leaf s637 s21) (.leaf s637 s22))))
    (.cutY 0.233211363971
    (.cutY 0.232945105204
    (.cutY 0.2328119758205 (.leaf s637 s23) (.leaf s637 s24))
    (.cutY 0.2330782345875 (.leaf s637 s25) (.leaf s637 s26)))
    (.cutY 0.233477622738
    (.cutY 0.2333444933545 (.leaf s637 s27) (.leaf s637 s28))
    (.cutY 0.2336107521215 (.leaf s637 s29)
    (.cutX 0.09215768317975
    (.cutY 0.23367731681325 (.leaf s638 s639)
    (.cutX 0.092124400833875
    (.cutY 0.233710599159125 (.leaf s640 s641) (.leaf s642 s643)) (.leaf s644 s645)))
    (.cutX 0.092190965525625
    (.cutY 0.233644034467375 (.leaf s646 s647) (.leaf s648 s649)) (.leaf s650 s651))))))))
private def col39 : Grid :=
  (.cutY 0.231613811369
    (.cutY 0.2306819056845
    (.cutY 0.2301493881505
    (.cutY 0.2298831293835 (.leaf s652 s1)
    (.cutY 0.230016258767 (.leaf s652 s2) (.leaf s652 s3)))
    (.cutY 0.2304156469175
    (.cutY 0.230282517534 (.leaf s652 s4) (.leaf s652 s5))
    (.cutY 0.230548776301 (.leaf s652 s6) (.leaf s652 s7))))
    (.cutY 0.231081293835
    (.cutY 0.230815035068 (.leaf s652 s8)
    (.cutY 0.2309481644515 (.leaf s652 s9) (.leaf s652 s10)))
    (.cutY 0.231347552602
    (.cutY 0.2312144232185 (.leaf s652 s11) (.leaf s652 s12))
    (.cutY 0.2314806819855 (.leaf s652 s13) (.leaf s652 s14)))))
    (.cutY 0.2325457170535
    (.cutY 0.2320131995195
    (.cutY 0.2317469407525 (.leaf s652 s15)
    (.cutY 0.231880070136 (.leaf s652 s16) (.leaf s652 s17)))
    (.cutY 0.2322794582865
    (.cutY 0.232146328903 (.leaf s652 s18) (.leaf s652 s19))
    (.cutY 0.23241258767 (.leaf s652 s20) (.leaf s652 s21))))
    (.cutY 0.2330782345875
    (.cutY 0.2328119758205
    (.cutY 0.232678846437 (.leaf s652 s22) (.leaf s652 s23))
    (.cutY 0.232945105204 (.leaf s652 s24) (.leaf s652 s25)))
    (.cutY 0.2333444933545
    (.cutY 0.233211363971 (.leaf s652 s26) (.leaf s652 s27))
    (.cutY 0.233477622738 (.leaf s652 s28)
    (.cutX 0.09229081256325
    (.cutY 0.23354418742975 (.leaf s653 s654)
    (.cutX 0.092257530217375
    (.cutY 0.233577469775625 (.leaf s655 s656) (.leaf s657 s658)) (.leaf s659 s660)))
    (.cutX 0.092324094909125
    (.cutY 0.233510905083875 (.leaf s661 s662) (.leaf s663 s664)) (.leaf s665 s666))))))))
private def col40 : Grid :=
  (.cutY 0.231613811369
    (.cutY 0.2306819056845
    (.cutY 0.2301493881505
    (.cutY 0.2298831293835 (.leaf s667 s1)
    (.cutY 0.230016258767 (.leaf s667 s2) (.leaf s667 s3)))
    (.cutY 0.2304156469175
    (.cutY 0.230282517534 (.leaf s667 s4) (.leaf s667 s5))
    (.cutY 0.230548776301 (.leaf s667 s6) (.leaf s667 s7))))
    (.cutY 0.231081293835
    (.cutY 0.230815035068 (.leaf s667 s8)
    (.cutY 0.2309481644515 (.leaf s667 s9) (.leaf s667 s10)))
    (.cutY 0.231347552602
    (.cutY 0.2312144232185 (.leaf s667 s11) (.leaf s667 s12))
    (.cutY 0.2314806819855 (.leaf s667 s13) (.leaf s667 s14)))))
    (.cutY 0.2325457170535
    (.cutY 0.2320131995195
    (.cutY 0.2317469407525 (.leaf s667 s15)
    (.cutY 0.231880070136 (.leaf s667 s16) (.leaf s667 s17)))
    (.cutY 0.2322794582865
    (.cutY 0.232146328903 (.leaf s667 s18) (.leaf s667 s19))
    (.cutY 0.23241258767 (.leaf s667 s20) (.leaf s667 s21))))
    (.cutY 0.232945105204
    (.cutY 0.232678846437 (.leaf s667 s22)
    (.cutY 0.2328119758205 (.leaf s667 s23) (.leaf s667 s24)))
    (.cutY 0.233211363971
    (.cutY 0.2330782345875 (.leaf s667 s25) (.leaf s667 s26))
    (.cutY 0.2333444933545 (.leaf s667 s27)
    (.cutX 0.09242394194675
    (.cutY 0.23341105804625 (.leaf s668 s669)
    (.cutX 0.092390659600875
    (.cutY 0.233444340392125 (.leaf s670 s671) (.leaf s672 s673)) (.leaf s674 s675)))
    (.cutX 0.092457224292625
    (.cutY 0.233377775700375 (.leaf s676 s677) (.leaf s678 s679)) (.leaf s680 s681))))))))
private def col41 : Grid :=
  (.cutY 0.2314806819855
    (.cutY 0.230548776301
    (.cutY 0.2301493881505
    (.cutY 0.2298831293835 (.leaf s682 s1)
    (.cutY 0.230016258767 (.leaf s682 s2) (.leaf s682 s3)))
    (.cutY 0.230282517534 (.leaf s682 s4)
    (.cutY 0.2304156469175 (.leaf s682 s5) (.leaf s682 s6))))
    (.cutY 0.2309481644515
    (.cutY 0.2306819056845 (.leaf s682 s7)
    (.cutY 0.230815035068 (.leaf s682 s8) (.leaf s682 s9)))
    (.cutY 0.2312144232185
    (.cutY 0.231081293835 (.leaf s682 s10) (.leaf s682 s11))
    (.cutY 0.231347552602 (.leaf s682 s12) (.leaf s682 s13)))))
    (.cutY 0.23241258767
    (.cutY 0.231880070136
    (.cutY 0.231613811369 (.leaf s682 s14)
    (.cutY 0.2317469407525 (.leaf s682 s15) (.leaf s682 s16)))
    (.cutY 0.232146328903
    (.cutY 0.2320131995195 (.leaf s682 s17) (.leaf s682 s18))
    (.cutY 0.2322794582865 (.leaf s682 s19) (.leaf s682 s20))))
    (.cutY 0.2328119758205
    (.cutY 0.2325457170535 (.leaf s682 s21)
    (.cutY 0.232678846437 (.leaf s682 s22) (.leaf s682 s23)))
    (.cutY 0.2330782345875
    (.cutY 0.232945105204 (.leaf s682 s24) (.leaf s682 s25))
    (.cutY 0.233211363971 (.leaf s682 s26)
    (.cutX 0.09255707133025
    (.cutY 0.23327792866275 (.leaf s683 s684)
    (.cutX 0.092523788984375
    (.cutY 0.233311211008625 (.leaf s685 s686) (.leaf s687 s688)) (.leaf s689 s690)))
    (.cutX 0.092590353676125
    (.cutY 0.233244646316875 (.leaf s691 s692) (.leaf s693 s694)) (.leaf s695 s696))))))))
private def col42 : Grid :=
  (.cutY 0.2314806819855
    (.cutY 0.230548776301
    (.cutY 0.2301493881505
    (.cutY 0.2298831293835 (.leaf s697 s1)
    (.cutY 0.230016258767 (.leaf s697 s2) (.leaf s697 s3)))
    (.cutY 0.230282517534 (.leaf s697 s4)
    (.cutY 0.2304156469175 (.leaf s697 s5) (.leaf s697 s6))))
    (.cutY 0.2309481644515
    (.cutY 0.2306819056845 (.leaf s697 s7)
    (.cutY 0.230815035068 (.leaf s697 s8) (.leaf s697 s9)))
    (.cutY 0.2312144232185
    (.cutY 0.231081293835 (.leaf s697 s10) (.leaf s697 s11))
    (.cutY 0.231347552602 (.leaf s697 s12) (.leaf s697 s13)))))
    (.cutY 0.2322794582865
    (.cutY 0.231880070136
    (.cutY 0.231613811369 (.leaf s697 s14)
    (.cutY 0.2317469407525 (.leaf s697 s15) (.leaf s697 s16)))
    (.cutY 0.2320131995195 (.leaf s697 s17)
    (.cutY 0.232146328903 (.leaf s697 s18) (.leaf s697 s19))))
    (.cutY 0.232678846437
    (.cutY 0.23241258767 (.leaf s697 s20)
    (.cutY 0.2325457170535 (.leaf s697 s21) (.leaf s697 s22)))
    (.cutY 0.232945105204
    (.cutY 0.2328119758205 (.leaf s697 s23) (.leaf s697 s24))
    (.cutY 0.2330782345875 (.leaf s697 s25)
    (.cutX 0.09269020071375
    (.cutY 0.23314479927925 (.leaf s698 s699)
    (.cutX 0.092656918367875
    (.cutY 0.233178081625125 (.leaf s700 s701) (.leaf s702 s703)) (.leaf s704 s705)))
    (.cutX 0.092723483059625
    (.cutY 0.233111516933375 (.leaf s706 s707) (.leaf s708 s709)) (.leaf s710 s711))))))))
private def col43 : Grid :=
  (.cutY 0.231347552602
    (.cutY 0.230548776301
    (.cutY 0.2301493881505
    (.cutY 0.2298831293835 (.leaf s712 s1)
    (.cutY 0.230016258767 (.leaf s712 s2) (.leaf s712 s3)))
    (.cutY 0.230282517534 (.leaf s712 s4)
    (.cutY 0.2304156469175 (.leaf s712 s5) (.leaf s712 s6))))
    (.cutY 0.2309481644515
    (.cutY 0.2306819056845 (.leaf s712 s7)
    (.cutY 0.230815035068 (.leaf s712 s8) (.leaf s712 s9)))
    (.cutY 0.231081293835 (.leaf s712 s10)
    (.cutY 0.2312144232185 (.leaf s712 s11) (.leaf s712 s12)))))
    (.cutY 0.232146328903
    (.cutY 0.2317469407525
    (.cutY 0.2314806819855 (.leaf s712 s13)
    (.cutY 0.231613811369 (.leaf s712 s14) (.leaf s712 s15)))
    (.cutY 0.231880070136 (.leaf s712 s16)
    (.cutY 0.2320131995195 (.leaf s712 s17) (.leaf s712 s18))))
    (.cutY 0.2325457170535
    (.cutY 0.2322794582865 (.leaf s712 s19)
    (.cutY 0.23241258767 (.leaf s712 s20) (.leaf s712 s21)))
    (.cutY 0.2328119758205
    (.cutY 0.232678846437 (.leaf s712 s22) (.leaf s712 s23))
    (.cutY 0.232945105204 (.leaf s712 s24)
    (.cutX 0.09282333009725
    (.cutY 0.23301166989575 (.leaf s713 s714)
    (.cutX 0.092790047751375
    (.cutY 0.233044952241625 (.leaf s715 s716) (.leaf s717 s718)) (.leaf s719 s720)))
    (.cutX 0.092856612443125
    (.cutY 0.232978387549875 (.leaf s721 s722) (.leaf s723 s724)) (.leaf s725 s726))))))))
private def col44 : Grid :=
  (.cutY 0.231347552602
    (.cutY 0.230548776301
    (.cutY 0.2301493881505
    (.cutY 0.2298831293835 (.leaf s727 s1)
    (.cutY 0.230016258767 (.leaf s727 s2) (.leaf s727 s3)))
    (.cutY 0.230282517534 (.leaf s727 s4)
    (.cutY 0.2304156469175 (.leaf s727 s5) (.leaf s727 s6))))
    (.cutY 0.2309481644515
    (.cutY 0.2306819056845 (.leaf s727 s7)
    (.cutY 0.230815035068 (.leaf s727 s8) (.leaf s727 s9)))
    (.cutY 0.231081293835 (.leaf s727 s10)
    (.cutY 0.2312144232185 (.leaf s727 s11) (.leaf s727 s12)))))
    (.cutY 0.232146328903
    (.cutY 0.2317469407525
    (.cutY 0.2314806819855 (.leaf s727 s13)
    (.cutY 0.231613811369 (.leaf s727 s14) (.leaf s727 s15)))
    (.cutY 0.231880070136 (.leaf s727 s16)
    (.cutY 0.2320131995195 (.leaf s727 s17) (.leaf s727 s18))))
    (.cutY 0.2325457170535
    (.cutY 0.2322794582865 (.leaf s727 s19)
    (.cutY 0.23241258767 (.leaf s727 s20) (.leaf s727 s21)))
    (.cutY 0.232678846437 (.leaf s727 s22)
    (.cutY 0.2328119758205 (.leaf s727 s23)
    (.cutX 0.09295645948075
    (.cutY 0.23287854051225 (.leaf s728 s729)
    (.cutX 0.092923177134875
    (.cutY 0.232911822858125 (.leaf s730 s731) (.leaf s732 s733)) (.leaf s734 s735)))
    (.cutX 0.092989741826625
    (.cutY 0.232845258166375 (.leaf s736 s737) (.leaf s738 s739)) (.leaf s740 s741))))))))
private def col45 : Grid :=
  (.cutY 0.2312144232185
    (.cutY 0.2304156469175
    (.cutY 0.230016258767
    (.cutY 0.2298831293835 (.leaf s742 s1) (.leaf s742 s2))
    (.cutY 0.2301493881505 (.leaf s742 s3)
    (.cutY 0.230282517534 (.leaf s742 s4) (.leaf s742 s5))))
    (.cutY 0.230815035068
    (.cutY 0.230548776301 (.leaf s742 s6)
    (.cutY 0.2306819056845 (.leaf s742 s7) (.leaf s742 s8)))
    (.cutY 0.2309481644515 (.leaf s742 s9)
    (.cutY 0.231081293835 (.leaf s742 s10) (.leaf s742 s11)))))
    (.cutY 0.2320131995195
    (.cutY 0.231613811369
    (.cutY 0.231347552602 (.leaf s742 s12)
    (.cutY 0.2314806819855 (.leaf s742 s13) (.leaf s742 s14)))
    (.cutY 0.2317469407525 (.leaf s742 s15)
    (.cutY 0.231880070136 (.leaf s742 s16) (.leaf s742 s17))))
    (.cutY 0.23241258767
    (.cutY 0.232146328903 (.leaf s742 s18)
    (.cutY 0.2322794582865 (.leaf s742 s19) (.leaf s742 s20)))
    (.cutY 0.2325457170535 (.leaf s742 s21)
    (.cutY 0.232678846437 (.leaf s742 s22)
    (.cutX 0.09308958886425
    (.cutY 0.23274541112875 (.leaf s743 s744)
    (.cutX 0.093056306518375
    (.cutY 0.232778693474625 (.leaf s745 s746) (.leaf s747 s748)) (.leaf s749 s750)))
    (.cutX 0.093122871210125
    (.cutY 0.232712128782875 (.leaf s751 s752) (.leaf s753 s754)) (.leaf s755 s756))))))))
private def col46 : Grid :=
  (.cutY 0.2312144232185
    (.cutY 0.2304156469175
    (.cutY 0.230016258767
    (.cutY 0.2298831293835 (.leaf s757 s1) (.leaf s757 s2))
    (.cutY 0.2301493881505 (.leaf s757 s3)
    (.cutY 0.230282517534 (.leaf s757 s4) (.leaf s757 s5))))
    (.cutY 0.230815035068
    (.cutY 0.230548776301 (.leaf s757 s6)
    (.cutY 0.2306819056845 (.leaf s757 s7) (.leaf s757 s8)))
    (.cutY 0.2309481644515 (.leaf s757 s9)
    (.cutY 0.231081293835 (.leaf s757 s10) (.leaf s757 s11)))))
    (.cutY 0.231880070136
    (.cutY 0.2314806819855
    (.cutY 0.231347552602 (.leaf s757 s12) (.leaf s757 s13))
    (.cutY 0.231613811369 (.leaf s757 s14)
    (.cutY 0.2317469407525 (.leaf s757 s15) (.leaf s757 s16))))
    (.cutY 0.2322794582865
    (.cutY 0.2320131995195 (.leaf s757 s17)
    (.cutY 0.232146328903 (.leaf s757 s18) (.leaf s757 s19)))
    (.cutY 0.23241258767 (.leaf s757 s20)
    (.cutY 0.2325457170535 (.leaf s757 s21)
    (.cutX 0.09322271824775
    (.cutY 0.23261228174525 (.leaf s758 s759)
    (.cutX 0.093189435901875
    (.cutY 0.232645564091125 (.leaf s760 s761) (.leaf s762 s763)) (.leaf s764 s765)))
    (.cutX 0.093256000593625
    (.cutY 0.232578999399375 (.leaf s766 s767) (.leaf s768 s769)) (.leaf s770 s771))))))))
private def col47 : Grid :=
  (.cutY 0.231081293835
    (.cutY 0.2304156469175
    (.cutY 0.230016258767
    (.cutY 0.2298831293835 (.leaf s772 s1) (.leaf s772 s2))
    (.cutY 0.2301493881505 (.leaf s772 s3)
    (.cutY 0.230282517534 (.leaf s772 s4) (.leaf s772 s5))))
    (.cutY 0.2306819056845
    (.cutY 0.230548776301 (.leaf s772 s6) (.leaf s772 s7))
    (.cutY 0.230815035068 (.leaf s772 s8)
    (.cutY 0.2309481644515 (.leaf s772 s9) (.leaf s772 s10)))))
    (.cutY 0.2317469407525
    (.cutY 0.231347552602
    (.cutY 0.2312144232185 (.leaf s772 s11) (.leaf s772 s12))
    (.cutY 0.2314806819855 (.leaf s772 s13)
    (.cutY 0.231613811369 (.leaf s772 s14) (.leaf s772 s15))))
    (.cutY 0.232146328903
    (.cutY 0.231880070136 (.leaf s772 s16)
    (.cutY 0.2320131995195 (.leaf s772 s17) (.leaf s772 s18)))
    (.cutY 0.2322794582865 (.leaf s772 s19)
    (.cutY 0.23241258767 (.leaf s772 s20)
    (.cutX 0.09335584763125
    (.cutY 0.23247915236175 (.leaf s773 s774)
    (.cutX 0.093322565285375
    (.cutY 0.232512434707625 (.leaf s775 s776) (.leaf s777 s778)) (.leaf s779 s780)))
    (.cutX 0.093389129977125
    (.cutY 0.232445870015875 (.leaf s781 s782) (.leaf s783 s784)) (.leaf s785 s786))))))))
private def col48 : Grid :=
  (.cutY 0.231081293835
    (.cutY 0.2304156469175
    (.cutY 0.230016258767
    (.cutY 0.2298831293835 (.leaf s787 s1) (.leaf s787 s2))
    (.cutY 0.2301493881505 (.leaf s787 s3)
    (.cutY 0.230282517534 (.leaf s787 s4) (.leaf s787 s5))))
    (.cutY 0.2306819056845
    (.cutY 0.230548776301 (.leaf s787 s6) (.leaf s787 s7))
    (.cutY 0.230815035068 (.leaf s787 s8)
    (.cutY 0.2309481644515 (.leaf s787 s9) (.leaf s787 s10)))))
    (.cutY 0.2317469407525
    (.cutY 0.231347552602
    (.cutY 0.2312144232185 (.leaf s787 s11) (.leaf s787 s12))
    (.cutY 0.2314806819855 (.leaf s787 s13)
    (.cutY 0.231613811369 (.leaf s787 s14) (.leaf s787 s15))))
    (.cutY 0.2320131995195
    (.cutY 0.231880070136 (.leaf s787 s16) (.leaf s787 s17))
    (.cutY 0.232146328903 (.leaf s787 s18)
    (.cutY 0.2322794582865 (.leaf s787 s19)
    (.cutX 0.09348897701475
    (.cutY 0.23234602297825 (.leaf s788 s789)
    (.cutX 0.093455694668875
    (.cutY 0.232379305324125 (.leaf s790 s791) (.leaf s792 s793)) (.leaf s794 s795)))
    (.cutX 0.093522259360625
    (.cutY 0.232312740632375 (.leaf s796 s797) (.leaf s798 s799)) (.leaf s800 s801))))))))
private def col49 : Grid :=
  (.cutY 0.2309481644515
    (.cutY 0.230282517534
    (.cutY 0.230016258767
    (.cutY 0.2298831293835 (.leaf s802 s1) (.leaf s802 s2))
    (.cutY 0.2301493881505 (.leaf s802 s3) (.leaf s802 s4)))
    (.cutY 0.230548776301
    (.cutY 0.2304156469175 (.leaf s802 s5) (.leaf s802 s6))
    (.cutY 0.2306819056845 (.leaf s802 s7)
    (.cutY 0.230815035068 (.leaf s802 s8) (.leaf s802 s9)))))
    (.cutY 0.231613811369
    (.cutY 0.2312144232185
    (.cutY 0.231081293835 (.leaf s802 s10) (.leaf s802 s11))
    (.cutY 0.231347552602 (.leaf s802 s12)
    (.cutY 0.2314806819855 (.leaf s802 s13) (.leaf s802 s14))))
    (.cutY 0.231880070136
    (.cutY 0.2317469407525 (.leaf s802 s15) (.leaf s802 s16))
    (.cutY 0.2320131995195 (.leaf s802 s17)
    (.cutY 0.232146328903 (.leaf s802 s18)
    (.cutX 0.09362210639825
    (.cutY 0.23221289359475 (.leaf s803 s804)
    (.cutX 0.093588824052375
    (.cutY 0.232246175940625 (.leaf s805 s806) (.leaf s807 s808)) (.leaf s809 s810)))
    (.cutX 0.093655388744125
    (.cutY 0.232179611248875 (.leaf s811 s812) (.leaf s813 s814)) (.leaf s815 s816))))))))
private def col50 : Grid :=
  (.cutY 0.2309481644515
    (.cutY 0.230282517534
    (.cutY 0.230016258767
    (.cutY 0.2298831293835 (.leaf s817 s1) (.leaf s817 s2))
    (.cutY 0.2301493881505 (.leaf s817 s3) (.leaf s817 s4)))
    (.cutY 0.230548776301
    (.cutY 0.2304156469175 (.leaf s817 s5) (.leaf s817 s6))
    (.cutY 0.2306819056845 (.leaf s817 s7)
    (.cutY 0.230815035068 (.leaf s817 s8) (.leaf s817 s9)))))
    (.cutY 0.2314806819855
    (.cutY 0.2312144232185
    (.cutY 0.231081293835 (.leaf s817 s10) (.leaf s817 s11))
    (.cutY 0.231347552602 (.leaf s817 s12) (.leaf s817 s13)))
    (.cutY 0.2317469407525
    (.cutY 0.231613811369 (.leaf s817 s14) (.leaf s817 s15))
    (.cutY 0.231880070136 (.leaf s817 s16)
    (.cutY 0.2320131995195 (.leaf s817 s17)
    (.cutX 0.09375523578175
    (.cutY 0.23207976421125 (.leaf s818 s819)
    (.cutX 0.093721953435875
    (.cutY 0.232113046557125 (.leaf s820 s821) (.leaf s822 s823)) (.leaf s824 s825)))
    (.cutX 0.093788518127625
    (.cutY 0.232046481865375 (.leaf s826 s827) (.leaf s828 s829)) (.leaf s830 s831))))))))
private def col51 : Grid :=
  (.cutY 0.230815035068
    (.cutY 0.230282517534
    (.cutY 0.230016258767
    (.cutY 0.2298831293835 (.leaf s832 s1) (.leaf s832 s2))
    (.cutY 0.2301493881505 (.leaf s832 s3) (.leaf s832 s4)))
    (.cutY 0.230548776301
    (.cutY 0.2304156469175 (.leaf s832 s5) (.leaf s832 s6))
    (.cutY 0.2306819056845 (.leaf s832 s7) (.leaf s832 s8))))
    (.cutY 0.231347552602
    (.cutY 0.231081293835
    (.cutY 0.2309481644515 (.leaf s832 s9) (.leaf s832 s10))
    (.cutY 0.2312144232185 (.leaf s832 s11) (.leaf s832 s12)))
    (.cutY 0.231613811369
    (.cutY 0.2314806819855 (.leaf s832 s13) (.leaf s832 s14))
    (.cutY 0.2317469407525 (.leaf s832 s15)
    (.cutY 0.231880070136 (.leaf s832 s16)
    (.cutX 0.09388836516525
    (.cutY 0.23194663482775 (.leaf s833 s834)
    (.cutX 0.093855082819375
    (.cutY 0.231979917173625 (.leaf s835 s836) (.leaf s837 s838)) (.leaf s839 s840)))
    (.cutX 0.093921647511125
    (.cutY 0.231913352481875 (.leaf s841 s842) (.leaf s843 s844)) (.leaf s845 s846))))))))
private def col52 : Grid :=
  (.cutY 0.230815035068
    (.cutY 0.230282517534
    (.cutY 0.230016258767
    (.cutY 0.2298831293835 (.leaf s847 s1) (.leaf s847 s2))
    (.cutY 0.2301493881505 (.leaf s847 s3) (.leaf s847 s4)))
    (.cutY 0.230548776301
    (.cutY 0.2304156469175 (.leaf s847 s5) (.leaf s847 s6))
    (.cutY 0.2306819056845 (.leaf s847 s7) (.leaf s847 s8))))
    (.cutY 0.231347552602
    (.cutY 0.231081293835
    (.cutY 0.2309481644515 (.leaf s847 s9) (.leaf s847 s10))
    (.cutY 0.2312144232185 (.leaf s847 s11) (.leaf s847 s12)))
    (.cutY 0.231613811369
    (.cutY 0.2314806819855 (.leaf s847 s13) (.leaf s847 s14))
    (.cutY 0.2317469407525 (.leaf s847 s15)
    (.cutX 0.09402149454875
    (.cutY 0.23181350544425 (.leaf s848 s849)
    (.cutX 0.093988212202875
    (.cutY 0.231846787790125 (.leaf s850 s851) (.leaf s852 s853)) (.leaf s854 s855)))
    (.cutX 0.094054776894625
    (.cutY 0.231780223098375 (.leaf s856 s857) (.leaf s858 s859)) (.leaf s860 s861)))))))
private def col53 : Grid :=
  (.cutY 0.2306819056845
    (.cutY 0.2301493881505
    (.cutY 0.2298831293835 (.leaf s862 s1)
    (.cutY 0.230016258767 (.leaf s862 s2) (.leaf s862 s3)))
    (.cutY 0.2304156469175
    (.cutY 0.230282517534 (.leaf s862 s4) (.leaf s862 s5))
    (.cutY 0.230548776301 (.leaf s862 s6) (.leaf s862 s7))))
    (.cutY 0.2312144232185
    (.cutY 0.2309481644515
    (.cutY 0.230815035068 (.leaf s862 s8) (.leaf s862 s9))
    (.cutY 0.231081293835 (.leaf s862 s10) (.leaf s862 s11)))
    (.cutY 0.2314806819855
    (.cutY 0.231347552602 (.leaf s862 s12) (.leaf s862 s13))
    (.cutY 0.231613811369 (.leaf s862 s14)
    (.cutX 0.09415462393225
    (.cutY 0.23168037606075 (.leaf s863 s864)
    (.cutX 0.094121341586375
    (.cutY 0.231713658406625 (.leaf s865 s866) (.leaf s867 s868)) (.leaf s869 s870)))
    (.cutX 0.094187906278125
    (.cutY 0.231647093714875 (.leaf s871 s872) (.leaf s873 s874)) (.leaf s875 s876)))))))
private def col54 : Grid :=
  (.cutY 0.2306819056845
    (.cutY 0.2301493881505
    (.cutY 0.2298831293835 (.leaf s877 s1)
    (.cutY 0.230016258767 (.leaf s877 s2) (.leaf s877 s3)))
    (.cutY 0.2304156469175
    (.cutY 0.230282517534 (.leaf s877 s4) (.leaf s877 s5))
    (.cutY 0.230548776301 (.leaf s877 s6) (.leaf s877 s7))))
    (.cutY 0.231081293835
    (.cutY 0.230815035068 (.leaf s877 s8)
    (.cutY 0.2309481644515 (.leaf s877 s9) (.leaf s877 s10)))
    (.cutY 0.231347552602
    (.cutY 0.2312144232185 (.leaf s877 s11) (.leaf s877 s12))
    (.cutY 0.2314806819855 (.leaf s877 s13)
    (.cutX 0.09428775331575
    (.cutY 0.23154724667725 (.leaf s878 s879)
    (.cutX 0.094254470969875
    (.cutY 0.231580529023125 (.leaf s880 s881) (.leaf s882 s883)) (.leaf s884 s885)))
    (.cutX 0.094321035661625
    (.cutY 0.231513964331375 (.leaf s886 s887) (.leaf s888 s889)) (.leaf s890 s891)))))))
private def col55 : Grid :=
  (.cutY 0.230548776301
    (.cutY 0.2301493881505
    (.cutY 0.2298831293835 (.leaf s892 s1)
    (.cutY 0.230016258767 (.leaf s892 s2) (.leaf s892 s3)))
    (.cutY 0.230282517534 (.leaf s892 s4)
    (.cutY 0.2304156469175 (.leaf s892 s5) (.leaf s892 s6))))
    (.cutY 0.2309481644515
    (.cutY 0.2306819056845 (.leaf s892 s7)
    (.cutY 0.230815035068 (.leaf s892 s8) (.leaf s892 s9)))
    (.cutY 0.2312144232185
    (.cutY 0.231081293835 (.leaf s892 s10) (.leaf s892 s11))
    (.cutY 0.231347552602 (.leaf s892 s12)
    (.cutX 0.09442088269925
    (.cutY 0.23141411729375 (.leaf s893 s894)
    (.cutX 0.094387600353375
    (.cutY 0.231447399639625 (.leaf s895 s896) (.leaf s897 s898)) (.leaf s899 s900)))
    (.cutX 0.094454165045125
    (.cutY 0.231380834947875 (.leaf s901 s902) (.leaf s903 s904)) (.leaf s905 s906)))))))
private def col56 : Grid :=
  (.cutY 0.230548776301
    (.cutY 0.2301493881505
    (.cutY 0.2298831293835 (.leaf s907 s1)
    (.cutY 0.230016258767 (.leaf s907 s2) (.leaf s907 s3)))
    (.cutY 0.230282517534 (.leaf s907 s4)
    (.cutY 0.2304156469175 (.leaf s907 s5) (.leaf s907 s6))))
    (.cutY 0.2309481644515
    (.cutY 0.2306819056845 (.leaf s907 s7)
    (.cutY 0.230815035068 (.leaf s907 s8) (.leaf s907 s9)))
    (.cutY 0.231081293835 (.leaf s907 s10)
    (.cutY 0.2312144232185 (.leaf s907 s11)
    (.cutX 0.09455401208275
    (.cutY 0.23128098791025 (.leaf s908 s909)
    (.cutX 0.094520729736875
    (.cutY 0.231314270256125 (.leaf s910 s911) (.leaf s912 s913)) (.leaf s914 s915)))
    (.cutX 0.094587294428625
    (.cutY 0.231247705564375 (.leaf s916 s917) (.leaf s918 s919)) (.leaf s920 s921)))))))
private def col57 : Grid :=
  (.cutY 0.2304156469175
    (.cutY 0.230016258767
    (.cutY 0.2298831293835 (.leaf s922 s1) (.leaf s922 s2))
    (.cutY 0.2301493881505 (.leaf s922 s3)
    (.cutY 0.230282517534 (.leaf s922 s4) (.leaf s922 s5))))
    (.cutY 0.230815035068
    (.cutY 0.230548776301 (.leaf s922 s6)
    (.cutY 0.2306819056845 (.leaf s922 s7) (.leaf s922 s8)))
    (.cutY 0.2309481644515 (.leaf s922 s9)
    (.cutY 0.231081293835 (.leaf s922 s10)
    (.cutX 0.09468714146625
    (.cutY 0.23114785852675 (.leaf s923 s924)
    (.cutX 0.094653859120375
    (.cutY 0.231181140872625 (.leaf s925 s926) (.leaf s927 s928)) (.leaf s929 s930)))
    (.cutX 0.094720423812125
    (.cutY 0.231114576180875 (.leaf s931 s932) (.leaf s933 s934)) (.leaf s935 s936)))))))
private def col58 : Grid :=
  (.cutY 0.2304156469175
    (.cutY 0.230016258767
    (.cutY 0.2298831293835 (.leaf s937 s1) (.leaf s937 s2))
    (.cutY 0.2301493881505 (.leaf s937 s3)
    (.cutY 0.230282517534 (.leaf s937 s4) (.leaf s937 s5))))
    (.cutY 0.2306819056845
    (.cutY 0.230548776301 (.leaf s937 s6) (.leaf s937 s7))
    (.cutY 0.230815035068 (.leaf s937 s8)
    (.cutY 0.2309481644515 (.leaf s937 s9)
    (.cutX 0.09482027084975
    (.cutY 0.23101472914325 (.leaf s938 s939)
    (.cutX 0.094786988503875
    (.cutY 0.231048011489125 (.leaf s940 s941) (.leaf s942 s943)) (.leaf s944 s945)))
    (.cutX 0.094853553195625
    (.cutY 0.230981446797375 (.leaf s946 s947) (.leaf s948 s949)) (.leaf s950 s951)))))))
private def col59 : Grid :=
  (.cutY 0.230282517534
    (.cutY 0.230016258767
    (.cutY 0.2298831293835 (.leaf s952 s1) (.leaf s952 s2))
    (.cutY 0.2301493881505 (.leaf s952 s3) (.leaf s952 s4)))
    (.cutY 0.230548776301
    (.cutY 0.2304156469175 (.leaf s952 s5) (.leaf s952 s6))
    (.cutY 0.2306819056845 (.leaf s952 s7)
    (.cutY 0.230815035068 (.leaf s952 s8)
    (.cutX 0.09495340023325
    (.cutY 0.23088159975975 (.leaf s953 s954)
    (.cutX 0.094920117887375
    (.cutY 0.230914882105625 (.leaf s955 s956) (.leaf s957 s958)) (.leaf s959 s960)))
    (.cutX 0.094986682579125
    (.cutY 0.230848317413875 (.leaf s961 s962) (.leaf s963 s964)) (.leaf s965 s966)))))))
private def col60 : Grid :=
  (.cutY 0.230282517534
    (.cutY 0.230016258767
    (.cutY 0.2298831293835 (.leaf s967 s1) (.leaf s967 s2))
    (.cutY 0.2301493881505 (.leaf s967 s3) (.leaf s967 s4)))
    (.cutY 0.230548776301
    (.cutY 0.2304156469175 (.leaf s967 s5) (.leaf s967 s6))
    (.cutY 0.2306819056845 (.leaf s967 s7)
    (.cutX 0.09508652961675
    (.cutY 0.23074847037625 (.leaf s968 s969)
    (.cutX 0.095053247270875
    (.cutY 0.230781752722125 (.leaf s970 s971) (.leaf s972 s973)) (.leaf s974 s975)))
    (.cutX 0.095119811962625
    (.cutY 0.230715188030375 (.leaf s976 s977) (.leaf s978 s979)) (.leaf s980 s981))))))
private def col61 : Grid :=
  (.cutY 0.2301493881505
    (.cutY 0.2298831293835 (.leaf s982 s1)
    (.cutY 0.230016258767 (.leaf s982 s2) (.leaf s982 s3)))
    (.cutY 0.2304156469175
    (.cutY 0.230282517534 (.leaf s982 s4) (.leaf s982 s5))
    (.cutY 0.230548776301 (.leaf s982 s6)
    (.cutX 0.09521965900025
    (.cutY 0.23061534099275 (.leaf s983 s984)
    (.cutX 0.095186376654375
    (.cutY 0.230648623338625 (.leaf s985 s986) (.leaf s987 s988)) (.leaf s989 s990)))
    (.cutX 0.095252941346125
    (.cutY 0.230582058646875 (.leaf s991 s992) (.leaf s993 s994)) (.leaf s995 s996))))))
private def col62 : Grid :=
  (.cutY 0.2301493881505
    (.cutY 0.2298831293835 (.leaf s997 s1)
    (.cutY 0.230016258767 (.leaf s997 s2) (.leaf s997 s3)))
    (.cutY 0.230282517534 (.leaf s997 s4)
    (.cutY 0.2304156469175 (.leaf s997 s5)
    (.cutX 0.09535278838375
    (.cutY 0.23048221160925 (.leaf s998 s999)
    (.cutX 0.095319506037875
    (.cutY 0.230515493955125 (.leaf s1000 s1001) (.leaf s1002 s1003)) (.leaf s1004 s1005)))
    (.cutX 0.095386070729625
    (.cutY 0.230448929263375 (.leaf s1006 s1007) (.leaf s1008 s1009)) (.leaf s1010 s1011))))))
private def col63 : Grid :=
  (.cutY 0.230016258767
    (.cutY 0.2298831293835 (.leaf s1012 s1) (.leaf s1012 s2))
    (.cutY 0.2301493881505 (.leaf s1012 s3)
    (.cutY 0.230282517534 (.leaf s1012 s4)
    (.cutX 0.09548591776725
    (.cutY 0.23034908222575 (.leaf s1013 s1014)
    (.cutX 0.095452635421375
    (.cutY 0.230382364571625 (.leaf s1015 s1016) (.leaf s1017 s1018)) (.leaf s1019 s1020)))
    (.cutX 0.095519200113125
    (.cutY 0.230315799879875 (.leaf s1021 s1022) (.leaf s1023 s1024)) (.leaf s1025 s1026))))))
private def col64 : Grid :=
  (.cutY 0.230016258767
    (.cutY 0.2298831293835 (.leaf s1027 s1) (.leaf s1027 s2))
    (.cutY 0.2301493881505 (.leaf s1027 s3)
    (.cutX 0.09561904715075
    (.cutY 0.23021595284225 (.leaf s1028 s1029)
    (.cutX 0.095585764804875
    (.cutY 0.230249235188125 (.leaf s1030 s1031) (.leaf s1032 s1033)) (.leaf s1034 s1035)))
    (.cutX 0.095652329496625
    (.cutY 0.230182670496375 (.leaf s1036 s1037) (.leaf s1038 s1039)) (.leaf s1040 s1041)))))
private def col65 : Grid :=
  (.cutY 0.2298831293835 (.leaf s1042 s1)
    (.cutY 0.230016258767 (.leaf s1042 s2)
    (.cutX 0.09575217653425
    (.cutY 0.23008282345875 (.leaf s1043 s1044)
    (.cutX 0.095718894188375
    (.cutY 0.230116105804625 (.leaf s1045 s1046) (.leaf s1047 s1048)) (.leaf s1049 s1050)))
    (.cutX 0.095785458880125
    (.cutY 0.230049541112875 (.leaf s1051 s1052) (.leaf s1053 s1054)) (.leaf s1055 s1056)))))
private def col66 : Grid :=
  (.cutY 0.2298831293835 (.leaf s1057 s1)
    (.cutX 0.09588530591775
    (.cutY 0.22994969407525 (.leaf s1058 s1059)
    (.cutX 0.095852023571875
    (.cutY 0.229982976421125 (.leaf s1060 s1061) (.leaf s1062 s1063)) (.leaf s1064 s1065)))
    (.cutX 0.095918588263625
    (.cutY 0.229916411729375 (.leaf s1066 s1067) (.leaf s1068 s1069)) (.leaf s1070 s1071))))
private def col67 : Grid :=
  (.cutX 0.09601843530125
    (.cutY 0.22981656469175 (.leaf s1072 s1073)
    (.cutX 0.095985152955375
    (.cutY 0.229849847037625 (.leaf s1074 s1075) (.leaf s1076 s1077)) (.leaf s1078 s1079)))
    (.cutX 0.096051717647125
    (.cutY 0.229783282345875 (.leaf s1080 s1081) (.leaf s1082 s1083)) (.leaf s1084 s1085)))

private def allCells : Grid :=
  (.cutX 0.091558600954
    (.cutX 0.0892954014345
    (.cutX 0.088097236983
    (.cutX 0.087564719449
    (.cutX 0.087298460682
    (.cutX 0.0871653312985 col0 col1)
    (.cutX 0.0874315900655 col2 col3))
    (.cutX 0.087830978216
    (.cutX 0.0876978488325 col4 col5)
    (.cutX 0.0879641075995 col6 col7)))
    (.cutX 0.088629754517
    (.cutX 0.08836349575
    (.cutX 0.0882303663665 col8 col9)
    (.cutX 0.0884966251335 col10 col11))
    (.cutX 0.088896013284
    (.cutX 0.0887628839005 col12 col13)
    (.cutX 0.0890291426675 col14
    (.cutX 0.089162272051 col15 col16)))))
    (.cutX 0.0903604365025
    (.cutX 0.0898279189685
    (.cutX 0.0895616602015
    (.cutX 0.089428530818 col17 col18)
    (.cutX 0.089694789585 col19 col20))
    (.cutX 0.0900941777355
    (.cutX 0.089961048352 col21 col22)
    (.cutX 0.090227307119 col23 col24)))
    (.cutX 0.0908929540365
    (.cutX 0.0906266952695
    (.cutX 0.090493565886 col25 col26)
    (.cutX 0.090759824653 col27 col28))
    (.cutX 0.0911592128035
    (.cutX 0.09102608342 col29 col30)
    (.cutX 0.091292342187 col31
    (.cutX 0.0914254715705 col32 col33))))))
    (.cutX 0.0938218004735
    (.cutX 0.092623636022
    (.cutX 0.092091118488
    (.cutX 0.091824859721
    (.cutX 0.0916917303375 col34 col35)
    (.cutX 0.0919579891045 col36 col37))
    (.cutX 0.092357377255
    (.cutX 0.0922242478715 col38 col39)
    (.cutX 0.0924905066385 col40 col41)))
    (.cutX 0.093156153556
    (.cutX 0.092889894789
    (.cutX 0.0927567654055 col42 col43)
    (.cutX 0.0930230241725 col44 col45))
    (.cutX 0.093422412323
    (.cutX 0.0932892829395 col46 col47)
    (.cutX 0.0935555417065 col48
    (.cutX 0.09368867109 col49 col50)))))
    (.cutX 0.0948868355415
    (.cutX 0.0943543180075
    (.cutX 0.0940880592405
    (.cutX 0.093954929857 col51 col52)
    (.cutX 0.094221188624 col53 col54))
    (.cutX 0.0946205767745
    (.cutX 0.094487447391 col55 col56)
    (.cutX 0.094753706158 col57 col58)))
    (.cutX 0.0954193530755
    (.cutX 0.0951530943085
    (.cutX 0.095019964925 col59 col60)
    (.cutX 0.095286223692 col61 col62))
    (.cutX 0.0956856118425
    (.cutX 0.095552482459 col63 col64)
    (.cutX 0.095818741226 col65
    (.cutX 0.0959518706095 col66 col67)))))))

set_option maxHeartbeats 600000000 in
private theorem valid : allCells.valid 0 1 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 600000000 in
private theorem volume : 0.000116124192997825448 ≤ allCells.mass := by
  decide +kernel

theorem mix012 (hn : threshold ≤ N) (he : Even N) :
    0.000116124192997825448 * BE11.base N ≤ BQ16.cross N 0 12 + 4.902e-12 * H N := by
  have h := grid_lower hn he allCells valid volume
  rw [show ((0.000116124192997825448:ℚ):ℝ) = 0.000116124192997825448 by norm_num] at h
  exact h

end Mesh

theorem cross_lower (hn : threshold ≤ N) (he : Even N) :
    0.001498273691403545110 * scale N < BQ16.cross N 0 12 := by
  have hb : 12.902338932367021202558811075889 * scale N < BE11.base N :=
    A93N16.base_two hn he
  linarith only [Mesh.mix012 hn he,hb,scale_ge hn,P13.hpos (above hn)]

/-- Gain over the floor already used in Full96, with its full unit weight. -/
def gain (N : ℕ) :=
  Full96.increment N - 0.0014975381268887153 * scale N / 6

theorem gain_floor (hn : threshold ≤ N) (he : Even N) :
    0.0000001225940858049683 * scale N < gain N := by
  unfold gain Full96.increment
  linarith only [cross_lower hn he,scale_ge hn,P13.hpos (above hn)]

open Full96 (savedCredit)
theorem chen_add (hn : threshold ≤ N) (he : Even N) :
    0.76683163949538888086740 * H N + savedCredit N + gain N < (D12 N:ℝ) := by
  have h := Full96.signed hn he
  unfold gain savedCredit A96N15.remainder
  linarith only [h,Full96.credit_floor hn he,A96N16.earned_floor hn he,
    scale_ge hn,P13.hpos (above hn)]

theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.76683176208947468583570 * H N + savedCredit N < (D12 N:ℝ) := by
  linarith only [chen_add hn he,gain_floor hn he,scale_ge hn]

theorem d12 (hn : threshold ≤ N) (he : Even N) :
    0.76683176208947468583570 * H N < (D12 N:ℝ) :=
  lt_of_le_of_lt (le_add_of_nonneg_right (Full96.saved_nn hn he)) (chen hn he)

theorem far_margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      ((A95N02.far N).card + B95N09.refund N + savedCredit N -
        2.086594085853894611860820357660792 * H N) < (D b170 N:ℝ) := by
  have h := chen hn he
  rw [P01.split b170,Nat.cast_add] at h
  linarith only [h,B95N09.two_price hn he,P13.hpos (above hn)]

theorem cross_gain (hn : threshold ≤ N) (he : Even N) :
    0.000000735564514829810 * scale N <
      BQ16.cross N 0 12 - 0.0014975381268887153 * scale N := by
  linarith only [cross_lower hn he]

#print axioms Mesh.mix012
#print axioms cross_gain
#print axioms cross_lower
#print axioms gain_floor
#print axioms chen_add
#print axioms chen
#print axioms d12
#print axioms far_margin
end Article169.A97N06
