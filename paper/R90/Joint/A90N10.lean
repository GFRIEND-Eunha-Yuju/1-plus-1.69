import Tight89
/-! Parity accounting and an unconditional improvement for the zero sector. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
open scoped Classical
namespace Article169.A90N10
open Real Finset
open V04 (size)
open C86N05 (strip W)
open A86N09 (z)
open A88N10
open B89N10
open Cut87 (bill)
open private Article169.B89N10.full_weighted Article169.B89N10.actual_charge from B89N10
variable {N : ℕ}

variable {x y l : ℝ}

/-- The two remainders of the secant and tangent have complementary
quadratic numerators. Their sum is constant on each lower slice. -/
private lemma discount (ha : 0.16935 ≤ x) (hb : x ≤ c)
    (hl : l = foot x) (hu : l ≤ y) (hy : y ≤ c) :
    ker x y ≤ lowerLine x l y - 5.45*(c-l)^2 := by
  obtain ⟨hl0,hlc,_⟩ := domain ha hb
  rw [← hl] at hl0 hlc
  have hxy : 0 < 1-x-y := by unfold c at *; linarith
  have hxl : 0 < 1-x-l := by linarith
  have hxc : 0 < 1-x-c := by unfold c at *; linarith
  have hx : 0 < x := by linarith
  have hx' : 0 < 1-x := by unfold c at *; linarith
  have hy' : 0 < y := by linarith
  have hm : 0 < mid l := by unfold mid c; linarith
  have hu1 : 1-x-l ≤ 0.55 := by
    have h : 0.45-x ≤ l := by rw [hl]; exact le_max_right _ _
    linarith
  have hu2 : 1-x-y ≤ 0.55 := by linarith
  have hm2 : mid l ≤ c := by unfold mid; linarith
  have hp : x*(1-x) ≤ 0.208 := by
    unfold c at hb
    linarith only [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ 1-0.2945-x by linarith)]
  have hp' : x*(1-x)*(1-x-c) ≤ 0.087 := by
    unfold c at hb ⊢
    linarith only [hb,mul_nonneg (sq_nonneg (x-0.27)) (show 0 ≤ 1.1655-x by linarith)]
  have hA : 21.8 ≤ 0.589 / (x*(1-x)*(1-x-c)*(1-x-l)*(1-x-y)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul (mul_le_mul hp' hu1 hxl.le (by norm_num)) hu2 hxy.le
      (by norm_num)]
  have hB : 21.8 ≤ (0.411-x) / (x*(1-x)*y*(mid l)^2) := by
    rw [le_div_iff₀ (by positivity)]
    have ht := mul_le_mul (mul_le_mul hp hy hy'.le (by norm_num))
      (pow_le_pow_left₀ hm.le hm2 2) (sq_nonneg _) (by unfold c; norm_num)
    unfold c at ht hb
    linarith only [ht,hb]
  have eq : lowerLine x l y - ker x y =
      (0.589 / (x*(1-x)*(1-x-c)*(1-x-l)*(1-x-y))) * ((y-l)*(c-y)) +
      ((0.411-x) / (x*(1-x)*y*(mid l)^2)) * (mid l-y)^2 := by
    rw [A88N10.ker,A88N10.fee,min_eq_right (by unfold c at hy; linarith),lowerLine]
    field_simp
    ring
  have hd : (y-l)*(c-y)+(mid l-y)^2 = (c-l)^2/4 := by unfold mid; ring
  linarith only [eq,hd,mul_le_mul_of_nonneg_right hA
    (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hy)),
    mul_le_mul_of_nonneg_right hB (sq_nonneg (mid l-y))]

private lemma discounted_area (hn : threshold ≤ N) (ha : 0.16935 ≤ x) (hb : x ≤ c)
    (hl : l = foot x) :
    (∑ s ∈ strip N l c, W N s * ker x (size N s)) ≤ lowerArea x l - 5.45*(c-l)^3 + eps*100 := by
  obtain ⟨hl0,hlc,hc⟩ := domain ha hb
  rw [← hl] at hl0 hlc
  have hx : 0 < x := by linarith
  have hx' : 0 < 1-x := by unfold c at hb; linarith
  have hxc : 0 < 1-x-c := by unfold c at *; linarith
  have hxl : 0 < 1-x-l := by linarith
  have hm : 0 < mid l := by unfold mid c; linarith
  have hnn : 0 ≤ lowerLine x l l - 5.45*(c-l)^2 := by
    refine le_trans ?_ (discount ha hb hl le_rfl hlc)
    have hf := (bounds ha hb hl.ge (hlc.trans hc)).1
    exact div_nonneg hf (mul_nonneg (mul_nonneg hx.le (by linarith)) hxl.le)
  have hmax : lowerLine x l c ≤ 100 := by
    rw [lowerLine,div_le_iff₀ (mul_pos hx hx')]
    have hyy : 0 ≤ (0.411-x)*((2*mid l-c)/(mid l)^2) := by
      apply mul_nonneg
      · unfold c at hb; linarith
      exact div_nonneg (by unfold mid; linarith) (sq_nonneg _)
    have h1 : (1-x-l-c+c)/((1-x-l)*(1-x-c)) ≤ 3 := by
      rw [sub_add_cancel,div_le_iff₀ (mul_pos hxl hxc)]
      have he : 0 ≤ 3*(1-x-c)-1 := by unfold c at *; linarith
      linarith only [mul_nonneg hxl.le he]
    linarith only [hyy,h1,mul_le_mul ha (show 0.7 ≤ 1-x by unfold c at hb; linarith)
      (by norm_num) hx.le]
  let g (y : ℝ) := lowerLine x l y - 5.45*(c-l)^2
  have hsup : g c ≤ 100 := by unfold g; linarith only [hmax,sq_nonneg (c-l)]
  let F (y : ℝ) := (y-l) * (g y + g l)/2
  have h := rise hn (by linarith only [hl0] : 0.10 ≤ l) hlc g F hnn (by
    intro u v hu huv hv
    have hmono : lowerLine x l u ≤ lowerLine x l v := by
      unfold lowerLine
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply sub_le_sub
      · exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) (by positivity))
          (by norm_num)
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _))
        (by unfold c at hb; linarith)
    have hg : g u ≤ g v := by unfold g; linarith only [hmono]
    refine ⟨hg,?_⟩
    have he : F v-F u = (v-u)*(g v + g u)/2 := by
      unfold F g lowerLine
      ring
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr huv)])
  refine (sum_le_sum fun s hs => mul_le_mul_of_nonneg_left
    (discount ha hb hl (mem_filter.mp hs).2.1 (mem_filter.mp hs).2.2) (W_nn _ _)).trans
      (h.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left hsup (by norm_num [eps]))))
  apply le_of_eq
  unfold F g lowerArea lowerLine mid
  ring


def curve4 (x y : ℝ) :=
  A88N10.factor x * (1 + (top x-y)^2/(top x)^2 + (top x-y)^4/((top x)^2*floorD x))

private lemma upper4 (ha : 0.16935 ≤ x) (hb : x ≤ c)
    (hl : c ≤ y) (hy : y ≤ top x) :
    ker x y ≤ curve4 x y := by
  have hx : 0 < x := by linarith
  have ht : 0 < top x := by unfold top; unfold c at hb; linarith
  have hd : 0 < floorD x := by
    unfold floorD c
    exact mul_pos (by norm_num) (by unfold c at hb; linarith)
  have hf : 0 ≤ A88N10.factor x := div_nonneg (by linarith) (by positivity)
  have hD : floorD x ≤ y*(1-x-y) := by
    unfold floorD
    unfold top at hy
    linarith only [mul_nonneg (sub_nonneg.mpr hl) (by linarith : 0 ≤ 1-x-y-c)]
  have hy' : 0 < y := by unfold c at hl; linarith
  have hz : 0 < 1-x-y := by unfold top at hy; linarith
  have eq : ker x y = A88N10.factor x *
      (1 + (top x-y)^2/(top x)^2 + (top x-y)^4/((top x)^2*(y*(1-x-y)))) := by
    rw [A88N10.ker,A88N10.fee,min_eq_left (by unfold c at hl; linarith),A88N10.factor]
    field_simp
    unfold top
    ring
  rw [eq,curve4]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hD (sq_nonneg _)))) hf

def savedArea (x : ℝ) :=
  A88N10.factor x * (2*(top x-c)^5/(15*(top x)^2*floorD x))

private lemma upper_area (hn : threshold ≤ N) (ha : 0.16935 ≤ x) (hb : x ≤ c) :
    (∑ s ∈ strip N c (top x), W N s * ker x (size N s)) ≤
      upperArea x - savedArea x + eps*100 := by
  have hc := (domain ha hb).2.2
  have hx : 0 < x := by linarith
  have ht : 0.35 ≤ top x := by unfold top; unfold c at hb; linarith
  have ht' : 0 < top x := by linarith
  have hd : 0.1 ≤ floorD x := by unfold floorD c; unfold c at hb; linarith
  have hd' : 0 < floorD x := by linarith
  have hf : 0 ≤ A88N10.factor x := div_nonneg (by linarith) (by positivity)
  have hnn : 0 ≤ curve4 x (top x) := mul_nonneg hf (by positivity)
  have hmax : curve4 x c ≤ 100 := by
    have h1 : A88N10.factor x ≤ 10 := by
      rw [A88N10.factor,div_le_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) ht 2) hx.le,hx]
    have hh : top x-c ≤ 0.2 := by unfold top c; linarith
    have h2 : (top x-c)^2/(top x)^2 ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [pow_le_pow_left₀ (sub_nonneg.mpr hc) hh 2,
        pow_le_pow_left₀ (by norm_num) ht 2]
    have h3 : (top x-c)^4/((top x)^2*floorD x) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [pow_le_pow_left₀ (sub_nonneg.mpr hc) hh 4,
        mul_le_mul (pow_le_pow_left₀ (by norm_num) ht 2) hd (by norm_num) (by positivity)]
    exact (mul_le_mul h1 (add_le_add (add_le_add le_rfl h2) h3)
      (by positivity) (by norm_num)).trans (by norm_num)
  let F (y : ℝ) := A88N10.factor x * (y - (top x-y)^3/(3*(top x)^2) -
    (top x-y)^5/(5*((top x)^2*floorD x)))
  have h := fall hn (by norm_num [c] : 0.10 ≤ c) hc (curve4 x) F hnn (by
    intro u v hu huv hv
    have hp := sub_nonneg.mpr hv
    have hq := sub_le_sub_left huv (top x)
    have hh := hp.trans hq
    refine ⟨mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hp hq 2) (by positivity)))
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hp hq 4) (by positivity))) hf,?_⟩
    have h2 : (v-u)*((top x-v)^2/(top x)^2) ≤
        (top x-u)^3/(3*(top x)^2)-(top x-v)^3/(3*(top x)^2) := by
      field_simp
      linarith only [mul_nonneg (sq_nonneg (v-u)) (by linarith : 0 ≤ 3*top x-u-2*v)]
    have h4 : (v-u)*((top x-v)^4/((top x)^2*floorD x)) ≤
        (top x-u)^5/(5*((top x)^2*floorD x))-(top x-v)^5/(5*((top x)^2*floorD x)) := by
      field_simp
      linarith only [mul_nonneg (sq_nonneg (v-u))
        (show 0 ≤ (top x-u)^3+2*(top x-u)^2*(top x-v)+3*(top x-u)*(top x-v)^2+
          4*(top x-v)^3 by positivity)]
    unfold F curve4
    rw [← mul_sub,mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ hf
    linarith only [h2,h4])
  refine (sum_le_sum fun s hs => mul_le_mul_of_nonneg_left
    (upper4 ha hb (mem_filter.mp hs).2.1 (mem_filter.mp hs).2.2) (W_nn _ _)).trans
      (h.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left hmax (by norm_num [eps]))))
  have hD : floorD x = (top x)^2-(top x-c)^2 := by unfold top floorD; ring
  apply le_of_eq
  unfold F upperArea savedArea
  rw [← mul_sub,← mul_sub]
  congr 1
  field_simp
  rw [hD]
  ring

def corrected (x : ℝ) := row x - 5.45*(c-foot x)^3 - savedArea x

theorem corrected_bound (hn : threshold ≤ N) (ha : 0.16935 ≤ x) (hb : x ≤ c) :
    inner N x ≤ corrected x := by
  obtain ⟨_,hl,hr⟩ := domain ha hb
  refine (cut_sum N _ hl hr (fun _ hs => inner_nn N ha hb hs)).trans ?_
  exact (add_le_add (discounted_area hn ha hb rfl) (upper_area hn ha hb)).trans_eq
    (by unfold corrected row; ring)

def highNum (x l : ℝ) :=
  32*(x-0.1165)*(top x-c)^5*(1-x-l)*mid l/(15*c)

lemma clear_corrected (ha : 0.16935 ≤ x) (hb : x ≤ c) (hl : foot x = l) (R : ℝ)
    (h : 0 ≤ (den x l * (R + 5.45*(c-l)^3) - num x l)*(1-x)^2 + highNum x l) :
    corrected x ≤ R := by
  rw [corrected,hl,sub_le_iff_le_add,sub_le_iff_le_add]
  apply clear ha hb hl
  have hx : 0 < x := by linarith
  have ht : 0 < 1-x := by unfold c at hb; linarith
  have hd : 0 < 1-x-c := by unfold c at *; linarith
  have hc : 0 < c := by norm_num [c]
  have eq : highNum x l = den x l * savedArea x * (1-x)^2 := by
    unfold highNum den savedArea A88N10.factor floorD top
    field_simp
    ring
  rw [eq] at h
  apply nonneg_of_mul_nonneg_left _ (show 0 < (1-x)^2 by positivity)
  linarith only [h]

def quart (a u v w j k x : ℝ) :=
  u + v*(x-a) - w*(x-a)^2 + j*(x-a)^3 - k*(x-a)^4

def area (a b u v w j k : ℝ) :=
  integral a b u v w + j*(b-a)^4/4 - k*(b-a)^5/5 + eps*j*(b-a)^3

private lemma cubic_step {p q : ℝ} (hp : 0 ≤ p) (hq : p ≤ q) :
    (q-p)*p^3 ≤ q^4/4-p^4/4 := by
  have h := hp.trans hq
  linarith only [mul_nonneg (sq_nonneg (q-p)) (show 0 ≤ q^2+2*p*q+3*p^2 by positivity)]

private lemma quart_step {p q : ℝ} (hp : 0 ≤ p) (hq : p ≤ q) :
    q^5/5-p^5/5 ≤ (q-p)*q^4 := by
  have h := hp.trans hq
  linarith only [mul_nonneg (sq_nonneg (q-p))
    (show 0 ≤ 4*q^3+3*p*q^2+2*p^2*q+p^3 by positivity)]

lemma panel4 (hn : threshold ≤ N) {a b u v w j k : ℝ}
    (ha : 0.16935 ≤ a) (hab : a ≤ b) (hb : b ≤ c)
    (hu : w*(b-a)^2 + k*(b-a)^4 ≤ u)
    (hv : 0 ≤ v) (hw : 0 ≤ w) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (hc : ∀ x, a ≤ x → x ≤ b → corrected x ≤ quart a u v w j k x) :
    (∑ r ∈ strip N a b, W N r * inner N (size N r)) ≤ area a b u v w j k := by
  let f (t : ℝ) := j*(t-a)^3
  let g (t : ℝ) := k*((b-a)^4-(t-a)^4)
  have hq := quad_integral hn (by linarith : 0.10 ≤ a) hab
    (by linarith only [hu] : w*(b-a)^2 ≤ u-k*(b-a)^4) hv hw
  have hr := rise hn (by linarith : 0.10 ≤ a) hab f (fun t => j*(t-a)^4/4)
    (by simp [f]) (by
      intro p q hp hpq _
      have hh := sub_nonneg.mpr hp
      have he := sub_le_sub_right hpq a
      unfold f
      exact ⟨mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh he 3) hj,
        by linarith only [mul_le_mul_of_nonneg_left (cubic_step hh he) hj]⟩)
  have hf := fall hn (by linarith : 0.10 ≤ a) hab g
    (fun t => k*((b-a)^4*(t-a)-(t-a)^5/5))
    (by simp [g]) (by
      intro p q hp hpq _
      have hh := sub_nonneg.mpr hp
      have he := sub_le_sub_right hpq a
      unfold g
      exact ⟨mul_le_mul_of_nonneg_left (sub_le_sub_left (pow_le_pow_left₀ hh he 4) _) hk,
        by linarith only [mul_le_mul_of_nonneg_left (quart_step hh he) hk]⟩)
  have eq : ∀ t, quart a u v w j k t =
      quad a (u-k*(b-a)^4) v w t + f t + g t := by
    intro t
    unfold quart quad f g
    ring
  refine le_trans (b:=∑ r ∈ strip N a b, W N r * quart a u v w j k (size N r)) ?_ ?_
  · refine sum_le_sum fun r hr => ?_
    obtain ⟨_,hl,hr⟩ := mem_filter.mp hr
    exact mul_le_mul_of_nonneg_left
      ((corrected_bound hn (ha.trans hl) (hr.trans hb)).trans (hc _ hl hr)) (W_nn _ _)
  simp only [eq,mul_add,sum_add_distrib]
  exact (add_le_add (add_le_add hq hr) hf).trans_eq (by unfold area integral f g; ring)

private lemma cert1 (x : ℝ) (ha : 0.16935 ≤ x) (hb : x ≤ 0.225) :
    corrected x ≤ quart 0.16935 0.2491706950 4.4178384220 10.7153119260 89.2612287300 223.8215855930 x := by
  apply clear_corrected (by linarith) (by unfold c; linarith)
    (show foot x = (0.45-x) from max_eq_right (by linarith))
  have eq : (den x (0.45-x) * (quart 0.16935 0.2491706950 4.4178384220 10.7153119260 89.2612287300 223.8215855930 x + 5.45*(c-(0.45-x))^3) - num x (0.45-x))*(1-x)^2 + highNum x (0.45-x) =
      (79857172438867961258684366803232081433681500000/709473228164190383493738409527249156303)*(x-0.16935)^0*(0.225-x)^12 +
      (12060240337122542734055198397853573844000000/709473228164190383493738409527249156303)*(x-0.16935)^1*(0.225-x)^11 +
      (65475548625245734844936240179736428690862800/709473228164190383493738409527249156303)*(x-0.16935)^2*(0.225-x)^10 +
      (38629413016735523964246767561403076868918114376139/7094732281641903834937384095272491563030)*(x-0.16935)^3*(0.225-x)^9 +
      (8677832119344116249751693844787867510149172637585660271/472982152109460255662492273018166104202000000)*(x-0.16935)^4*(0.225-x)^8 +
      (598433735982069851159312213856969079883977754186319209/24893797479445276613815382790429794958000000)*(x-0.16935)^5*(0.225-x)^7 +
      (703730205851624506533137496506687911738096440031537/56307399060650030436010984883115012405000)*(x-0.16935)^6*(0.225-x)^6 +
      (156157463611965638019650256514697703600726927631/152574887777245243762094281618763259420000)*(x-0.16935)^7*(0.225-x)^5 +
      (38333341922773044113944046320527939625583801/61029955110898097504837712647505303768)*(x-0.16935)^8*(0.225-x)^4 +
      (78058503495493349085874146623111356286610419375/22886233166586786564314142242814488913)*(x-0.16935)^9*(0.225-x)^3 +
      (56314772776861272416500647719430438981822687500/22886233166586786564314142242814488913)*(x-0.16935)^10*(0.225-x)^2 +
      (11968427577027778968944277839139427770578125000/22886233166586786564314142242814488913)*(x-0.16935)^11*(0.225-x)^1 +
      (26804520736820516910749502950017187500000/22886233166586786564314142242814488913)*(x-0.16935)^12*(0.225-x)^0 := by
    unfold highNum num den mid top c eps quart
    ring
  rw [eq]
  have h1 := sub_nonneg.mpr ha
  have h2 := sub_nonneg.mpr hb
  positivity

private lemma cert2 (x : ℝ) (ha : 0.225 ≤ x) (hb : x ≤ 0.2945) :
    corrected x ≤ quart 0.225 0.4751349211 0.9664470200 62.3463423490 185.7273774160 769.2322303000 x := by
  apply clear_corrected (by linarith) (by unfold c; linarith)
    (show foot x = x from max_eq_left (by linarith))
  have eq : (den x x * (quart 0.225 0.4751349211 0.9664470200 62.3463423490 185.7273774160 769.2322303000 x + 5.45*(c-x)^3) - num x x)*(1-x)^2 + highNum x x =
      (25606387358638840041812062500000000/988396511708492624120226499)*(x-0.225)^0*(0.2945-x)^12 +
      (601760573105704374785000000000/988396511708492624120226499)*(x-0.225)^1*(0.2945-x)^11 +
      (3210127543471844099284187500000/988396511708492624120226499)*(x-0.225)^2*(0.2945-x)^10 +
      (3176693029990716890528632143675250000/2965189535125477872360679497)*(x-0.225)^3*(0.2945-x)^9 +
      (6709692480671615125703158953280391875/1976793023416985248240452998)*(x-0.225)^4*(0.2945-x)^8 +
      (24670861573058545347880158459314057225/5930379070250955744721358994)*(x-0.225)^5*(0.2945-x)^7 +
      (1479512356690194398646345491222598202133/735367004711118512345448515256)*(x-0.225)^6*(0.2945-x)^6 +
      (12005025334346794890875741111518867/367683502355559256172724257628)*(x-0.225)^7*(0.2945-x)^5 +
      (36040237926744073776537645001284335441/1838417511777796280863621288140000)*(x-0.225)^8*(0.2945-x)^4 +
      (6514959902957779340613574873753980697907781/15320145931481635673863510734500000)*(x-0.225)^9*(0.2945-x)^3 +
      (254951988910800720318832733394972898208032279/919208755888898140431810644070000000)*(x-0.225)^10*(0.2945-x)^2 +
      (4041547682302588872272460482508365682910583/76600729657408178369317553672500000)*(x-0.225)^11*(0.2945-x)^1 +
      (4320176056777983216967506943541217/130052172593222713700029802500000)*(x-0.225)^12*(0.2945-x)^0 := by
    unfold highNum num den mid top c eps quart
    ring
  rw [eq]
  have h1 := sub_nonneg.mpr ha
  have h2 := sub_nonneg.mpr hb
  positivity

theorem integral_bound (hn : threshold ≤ N) : volume N ≤ 0.0494949729420 := by
  have h1 := panel4 hn (by norm_num) (by norm_num) (by norm_num [c])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) cert1
  have h2 := panel4 hn (by norm_num) (by norm_num) (by norm_num [c])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) cert2
  refine (cut_sum N (fun r => W N r * inner N (size N r))
    (by norm_num : (0.16935:ℝ) ≤ 0.225) (by norm_num : (0.225:ℝ) ≤ 0.2945) ?_).trans
      ((add_le_add h1 h2).trans (by norm_num [area,integral,eps]))
  intro r hr
  obtain ⟨_,ha,hb⟩ := mem_filter.mp hr
  exact mul_nonneg (W_nn _ _) (sum_nonneg fun _ hs => inner_nn N ha hb hs)


theorem price_bound (hn : threshold ≤ N) (he : Even N) :
    bill N (target N) ≤ 0.3959693458000 * H N := by
  have hp := P13.hpos (above hn)
  linarith only [B89N05.Triangle.reduction hn he,hp,
    mul_le_mul_of_nonneg_left (integral_bound hn) hp.le]

theorem rough_bound (hn : threshold ≤ N) (he : Even N) :
    3 * ((z N:ℝ)+1) + H N / 10^90 + pool N (rough N) ≤ 0.3960477872000 * H N := by
  have hp := P13.hpos (above hn)
  have h := sum_le_sum (s:=box N) (fun _ h => pointwise hn h)
  rw [← mul_sum] at h
  conv_rhs at h => rw [A88N10.box,sum_sigma]
  have hi : (∑ r ∈ strip N 0.16935 0.2945, ∑ s ∈ ys N r,
      W N r * (W N s * ker (size N r) (size N s))) ≤ volume N := by
    refine sum_le_sum fun r hr => ?_
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (W_nn _ _)
    refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_
    intro s hs _
    obtain ⟨_,ha,hb⟩ := mem_filter.mp hr
    obtain ⟨_,hl,hu⟩ := mem_filter.mp hs
    obtain ⟨hf,_,hz,hx,hy⟩ := bounds ha hb hl hu
    exact mul_nonneg (W_nn _ _) (div_nonneg hf (mul_nonneg (mul_pos hx hy).le (by linarith)))
  have hm := h.trans (mul_le_mul_of_nonneg_left hi (by positivity))
  have hw := Article169.B89N10.full_weighted hn he
  change pool N (rough N) ≤ _ at hw
  linarith only [hp,hm,hw,Product86.cutoff_small hn,
    mul_le_mul_of_nonneg_left (integral_bound hn) hp.le]

theorem tilt_bound (hn : threshold ≤ N) (he : Even N) {c : ℝ} (hc : |c| ≤ 1) :
    (1+c) * Cut87.bill N (target N) + pool N (back N c) + ((z N:ℝ)+1) + H N / 10^90 ≤
      0.3960477872000 * H N + c * pool N (osc N) := by
  have h0 : 0 ≤ 1+c := by linarith only [(abs_le.mp hc).1]
  have h : (1+c) * (∑ i ∈ box N, price N i * actual N (prod i)) +
      pool N (back N c) ≤ pool N (rough N) + c * pool N (osc N) := by
    unfold pool
    rw [mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    rw [mul_left_comm (1+c),mul_left_comm c,←mul_add,←mul_add]
    apply mul_le_mul_of_nonneg_left _ (box_nn hi)
    rw [actual,events,←sum_boole,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
    exact sum_le_sum fun q _ => tilt hn _ hc
  linarith only [h,rough_bound hn he,mul_le_mul_of_nonneg_left (Article169.B89N10.actual_charge hn) h0,
    mul_le_mul_of_nonneg_right (abs_le.mp hc).2 (show 0 ≤ (z N:ℝ)+1 by positivity)]


def negativeMass (N : ℕ) := pool N (back N (-1)) / 2
def positiveMass (N : ℕ) := pool N (back N 1) / 2

theorem parity (N : ℕ) :
    positiveMass N + negativeMass N = pool N (back N 0) := by
  have h : pool N (back N 1) + pool N (back N (-1)) = 2 * pool N (back N 0) := by
    unfold pool
    rw [← sum_add_distrib,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [←mul_add,←sum_add_distrib,mul_left_comm (2:ℝ)]
    refine congrArg (price N i * ·) ?_
    rw [mul_sum]
    exact sum_congr rfl fun q _ => back_split N _

  unfold positiveMass negativeMass
  linarith only [h]

theorem components (hn : threshold ≤ N) :
    angular N ≤ negativeMass N ∧ 0.039 * (threeThree N).card ≤ positiveMass N := by
  unfold negativeMass positiveMass
  exact ⟨by linarith only [angular_refund hn (c:=-1) (by norm_num)],
    by linarith only [(self_returns hn).1]⟩

theorem dual (hn : threshold ≤ N) (he : Even N) :
    bill N (target N) + positiveMass N ≤
      min (0.3960477872000 * H N - negativeMass N)
          (0.1980238936000 * H N + pool N (osc N)/2) := by
  have hp := P13.hpos (above hn)
  have hz := Nat.cast_nonneg (α:=ℝ) (z N)
  refine le_min ?_ ?_
  · linarith only [parity N,tilt_bound hn he (c:=0) (by norm_num),hp,hz]
  unfold positiveMass
  linarith only [tilt_bound hn he (c:=1) (by norm_num),hp,hz]

theorem zero (hn : threshold ≤ N) (he : Even N) :
    bill N (target N) + Tight89.margin N ≤ 0.3966957602920 * H N := by
  have hd := dual hn he
  have hp := P13.hpos (above hn)
  obtain ⟨ha,ht⟩ := components hn
  unfold Tight89.margin Tight89.floorPrice
  rw [← add_sub_assoc,sub_le_comm]
  refine le_min (by linarith only [price_bound hn he,hp]) ?_
  rw [le_sub_iff_add_le]
  exact le_min (by linarith only [hd.trans (min_le_left _ _),hp,ha,ht])
    (by linarith only [hd.trans (min_le_right _ _),hp,ht])

#print axioms price_bound
#print axioms dual
#print axioms zero
/-- A row is tested for the existence of a reflected exterior pair. Its
price counts once, even if the original triple has multiple openings. -/
def offCross (N : ℕ) := (rows N).filter fun a =>
  ¬ ∃ v ∈ cross N, value a = N-v.1*v.2

def outsideEven (N : ℕ) :=
  ∑ a ∈ offCross N, price N a.1 * back N (-1) (N-value a) / 2

theorem outsideEven_nn (N : ℕ) : 0 ≤ outsideEven N :=
  sum_nonneg fun _ ha => div_nonneg
    (mul_nonneg (box_nn (mem_sigma.mp (mem_filter.mp ha).1).1)
      (back_nn _ _ (by norm_num))) (by norm_num)

theorem negative_exact (hn : threshold ≤ N) :
    negativeMass N = angular N + outsideEven N := by
  have eq : negativeMass N =
      ∑ a ∈ rows N, price N a.1 * back N (-1) (N-value a) / 2 := by
    rw [negativeMass,rows,← sum_div,sum_sigma]
    simp only [pool,value,mul_sum]
  rw [eq,angular,outsideEven,offCross,sum_filter]
  unfold angles
  rw [sum_comm,← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : ∃ v ∈ cross N, value a = N-v.1*v.2
  · rw [ite_eq_right (not_not.mpr h),add_zero]
    obtain ⟨v,hv,he⟩ := h
    rw [sum_eq_single_of_mem v hv,ite_eq_left he]
    · have hx := (mem_filter.mp hv).1
      obtain ⟨hr,hl⟩ := pair_facts hn hx
      rw [he,Nat.sub_sub_self (mem_filter.mp hx).2]
      norm_num [back,osc,hl,hr]
    intro u hu huv
    exact ite_eq_right (fun he' => huv (reflected_inj N hu hv (he'.symm.trans he)))
  rw [ite_eq_left h,sum_eq_zero (fun v hv => ite_eq_right fun e => h ⟨v,hv,e⟩),zero_add]

/-- Non-crossing even composites. No squarefreeness restriction. -/
def evenRows (N : ℕ) := (offCross N).filter fun a =>
  rough N (N-value a) = 1 ∧ 2 ≤ (N-value a).primeFactorsList.length ∧
  Even (N-value a).primeFactorsList.length

theorem even_floor (hn : threshold ≤ N) :
    0.039 * (evenRows N).card ≤ outsideEven N := by
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  unfold outsideEven
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show evenRows N ⊆ offCross N from filter_subset _ _) fun a ha _ =>
      div_nonneg (mul_nonneg (box_nn (mem_sigma.mp (mem_filter.mp ha).1).1)
        (back_nn _ _ (by norm_num))) (by norm_num))
  refine sum_le_sum fun a ha => ?_
  obtain ⟨h,hr,hl,he⟩ := mem_filter.mp ha
  rw [back,ite_eq_left hl,osc,hr,pow_succ,he.neg_one_pow]
  linarith only [(row_facts hn (mem_filter.mp h).1).2.2]

/-- The negative tilt never needs a conjectural cancellation estimate.
At coefficient -1 the target disappears, leaving a cap on the sum of
the oscillation and twice the negative mass. -/
theorem negative_cap (hn : threshold ≤ N) (he : Even N) :
    pool N (osc N) + 2 * angular N + 2 * outsideEven N + ((z N:ℝ)+1) + H N / 10^90 ≤
      0.3960477872000 * H N := by
  have h := negative_exact hn
  unfold negativeMass at h
  linarith only [tilt_bound hn he (c:=-1) (by norm_num),h]

/-- The old angular branch is strictly dominated for every admissible N. -/
theorem separated (hn : threshold ≤ N) (he : Even N) :
    0.1987505953082795175 * H N + pool N (osc N)/2 +
      0.0007267017082795175 * H N + outsideEven N <
    0.397501190616559035 * H N - angular N := by
  linarith only [negative_cap hn he,P13.hpos (above hn),Nat.cast_nonneg (α:=ℝ) (z N)]

theorem simplify_price (hn : threshold ≤ N) (he : Even N) :
    Tight89.floorPrice N = min (0.397422462 * H N)
      (0.1987505953082795175 * H N + pool N (osc N)/2 - 0.039 * (threeThree N).card) := by
  have h : 0.1987505953082795175 * H N + pool N (osc N)/2 ≤
      0.397501190616559035 * H N - angular N := by
    linarith only [separated hn he,outsideEven_nn N,P13.hpos (above hn)]
  rw [Tight89.floorPrice,min_eq_right h]

#print axioms negative_exact
#print axioms even_floor
#print axioms negative_cap
#print axioms simplify_price


/-- Use actual rough mass for the signed alternative. This only charges
the small-prime outputs once. -/
theorem signed_actual (hn : threshold ≤ N) :
    bill N (target N) + positiveMass N ≤
      (pool N (rough N) + pool N (osc N))/2 + ((z N:ℝ)+1) := by
  have h : (1+(1:ℝ)) * (∑ i ∈ box N, price N i * actual N (prod i)) +
      pool N (back N 1) ≤ pool N (rough N) + 1 * pool N (osc N) := by
    unfold pool
    rw [mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    rw [mul_left_comm (1+(1:ℝ)),mul_left_comm (1:ℝ),←mul_add,←mul_add]
    apply mul_le_mul_of_nonneg_left _ (box_nn hi)
    rw [actual,events,←sum_boole,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
    exact sum_le_sum fun q _ => tilt hn _ (by norm_num)
  unfold positiveMass
  linarith only [h,Article169.B89N10.actual_charge hn]

def signedPrice (N : ℕ) :=
  (pool N (rough N) + pool N (osc N))/2 + ((z N:ℝ)+1) - positiveMass N

def saving (N : ℕ) := max 0 (0.3959693458000 * H N - signedPrice N)

theorem sharp (hn : threshold ≤ N) (he : Even N) :
    bill N (target N) + saving N ≤ 0.3959693458000 * H N := by
  rw [saving,add_max,max_le_iff,signedPrice]
  exact ⟨by simpa using price_bound hn he,by linarith only [signed_actual hn]⟩

theorem improvement (hn : threshold ≤ N) (he : Even N) :
    Tight89.margin N + 0.0007267017080 * H N ≤ (0.397422462 - 0.3959693458000) * H N + saving N := by
  have hp := P13.hpos (above hn)
  rw [Tight89.margin,simplify_price hn he]
  have h := rough_bound hn he
  have g : 0.3959693458000 * H N - signedPrice N ≤ saving N := le_max_right _ _
  unfold signedPrice at g
  rcases le_total (0.397422462 * H N)
      (0.1987505953082795175 * H N + pool N (osc N)/2 - 0.039 * (threeThree N).card) with hl|hl
  · rw [min_eq_left hl]
    linarith only [hp,show 0 ≤ saving N from le_max_left _ _]
  rw [min_eq_right hl]
  linarith only [hp,h,g,(components hn).2,Nat.cast_nonneg (α:=ℝ) (z N)]

open B89N15 (retained)
open B89N05.Triangle (central)
open A88N14 (unusedError)
open Tight89 (extra)
open Close86 (gap)

def credit (N : ℕ) := saving N + retained N

theorem left (hn : threshold ≤ N) (he : Even N) :
    Close87.left N + credit N ≤ 0.868317420945486861 * H N := by
  unfold credit
  linarith only [B89N15.joint hn he,Reduce88.separate hn he,B89N05.Triangle.central hn he,sharp hn he]

theorem net (hn : threshold ≤ N) (he : Even N) :
    Close87.net N + credit N ≤ 0.801573438059086861 * H N := by
  have hx : Panel87.remaining N \ C86N04.four N ⊆ A88N04.three N := by
    intro p hp
    obtain ⟨hr,hf⟩ := mem_sdiff.mp hp
    obtain ⟨hl,hu,h⟩ := Panel87.shape hn hr
    refine mem_filter.mpr ⟨hr,?_⟩
    rcases h with h|⟨hb,h|h⟩
    · exact h.2.1
    · exact h
    exact (hf (mem_filter.mpr ⟨mem_filter.mpr ⟨hl,by omega⟩,hb,h.1⟩)).elim
  have hv : bill N (Panel87.remaining N \ C86N04.four N) ≤ bill N (A88N04.three N) :=
    sum_le_sum_of_subset_of_nonneg hx fun p hp _ =>
      (mem_filter.mp (Panel87.shape hn (mem_filter.mp hp).1).1).2.le
  unfold Close87.net credit
  linarith only [B89N15.joint hn he,hv,Cut87.cut N (Panel87.remaining N) (C86N04.four N)
    (filter_subset _ _),sharp hn he]


def receipts (N : ℕ) := credit N + unusedError N + extra N

theorem refund (hn : threshold ≤ N) (he : Even N) :
    receipts N < 0.558726887685486861 * H N + 0.178 * gap N := by
  unfold receipts
  linarith only [left hn he,Tight89.lower hn he]

theorem refund89 (hn : threshold ≤ N) (he : Even N) :
    Tight89.receipts N < 0.559453302177486861 * H N + 0.178 * gap N := by
  have h := refund hn he
  unfold receipts credit at h
  unfold Tight89.receipts Tight89.credit
  linarith only [h,improvement hn he]

/- An unconditional alternative. The first disjunct remains to be
excluded before the pointwise target can be claimed. -/
open Charge55 in
theorem alternative (hn : threshold ≤ N) (he : Even N) :
    (receipts N < 0.558726887685486861 * H N ∧ Tight89.receipts N < 0.559453302177486861 * H N) ∨
      (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  rcases lt_or_ge 0 (gap N) with h|h
  · exact Or.inr (sub_pos.mp h)
  exact Or.inl ⟨by linarith only [refund hn he,h],by linarith only [refund89 hn he,h]⟩

#print axioms integral_bound
#print axioms separated
#print axioms signed_actual
#print axioms sharp
#print axioms improvement
#print axioms net
#print axioms left
#print axioms refund
#print axioms refund89
#print axioms alternative
end Article169.A90N10
