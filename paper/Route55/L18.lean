import Route54.U17
import Route54.T07
import Route54.U06
import Route54.U16

/-! One progression budget for a family of opened Buchstab rows. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
open scoped Classical
namespace Article169.BL18
open Finset Filter Real Kernel53 Ideal53 Scheme53 Sift Wider51 V04
attribute [local irreducible] Mertens52.start Mertens52.eps

variable {N d q l : ℕ} {c D : ℝ} {k : List ℕ} {t : Finset ℕ} {s : Schedule}

private abbrev divs (N : ℕ) (c : ℝ) := (modulus (small N c)).divisors

private theorem prod_pos' (N : ℕ) (c : ℝ) : 0 < modulus (small N c) :=
  prod_pos fun p hp => (is_prime N c p hp).pos

/-- The zero extension permits sums over complete divisor sets. -/
def charge (N m : ℕ) : ℝ :=
  if m ∈ slice N then 4 * |Ux17.E N m| else 0

theorem charge_nonneg (N m : ℕ) : 0 ≤ charge N m := by
  unfold charge
  split <;> positivity

/-- This includes the discrepancy at the base modulus. -/
def loss (up : Bool) (N d : ℕ) (c D : ℝ) :=
  |test up N d c D (realAP N) - Ideal53.price up N d c D (T09.X N)|

def Fits (N d : ℕ) (c D : ℝ) : Prop :=
  (d:ℝ) * Kernel53.level N c D ≤ (N:ℝ)^(0.499899:ℝ)

private theorem inside (hn : threshold ≤ N) (hd : 0 < d) (hr : d.Coprime N)
    (hD : Fits N d c D) (hq : q ∈ divs N c) (hu : (q:ℝ) ≤ T04.width N c D) :
    d*q ∈ slice N := by
  have hm : (modulus (small N c)).Coprime N :=
    (Sift.coprime (mem_powerset.mpr (Subset.refl _))).symm
  have hv := (Nat.mem_divisors.mp hq).1
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd (Nat.pos_of_dvd_of_pos hv
    (prod_pos' N c)), Nat.le_floor ?_⟩, hr.mul_left (Nat.Coprime.of_dvd_left hv hm)⟩
  rw [Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)).trans (Ux17.width_le hn hD)

theorem test_loss (hn : threshold ≤ N) (hd : 0 < d) (hr : d.Coprime N)
    (hc : 0 < c) (hs : separated N d c) (hD : Fits N d c D) (up : Bool) :
    loss up N d c D ≤ ∑ u ∈ (modulus (small N c)).divisors, charge N (d*u) := by
  have h1 : 1 ∈ divs N c := Nat.one_mem_divisors.mpr (prod_pos' N c).ne'
  have hN : 1 ≤ N := (show 1 < N from above hn).le
  have hmem : d ∈ slice N := by
    have hu : (d:ℝ) ≤ (N:ℝ)^(0.4999:ℝ) := by
      have hz : 1 ≤ Kernel53.level N c D :=
        ((S10.z_gt_one_iff hn).mpr hc).le.trans (le_max_left _ _)
      exact ((le_mul_of_one_le_right (Nat.cast_nonneg d) hz).trans hD).trans
        (rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by norm_num))
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hd,Nat.le_floor hu⟩,hr⟩
  have hb : |T04.beta up N c D * Ux17.E N d| ≤ 3 * |Ux17.E N d| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ((Ux06.beta_abs hn hc up D).trans (by norm_num)) (abs_nonneg _)
  let g (u : ℕ) := if u = 1 then 3 * |Ux17.E N d| else 0
  have hg : ∑ u ∈ divs N c, g u = 3 * |Ux17.E N d| := by simp [g,h1]
  have eq : test up N d c D (realAP N) - Ideal53.price up N d c D (T09.X N) =
      (∑ u ∈ divs N c, Kernel53.coeff up N c D u * Ux17.E N (Nat.lcm d u)) +
        T04.beta up N c D * Ux17.E N d := by
    rw [← Ux17.test_eq hs]
    unfold Ux17.center T04.center Ux17.E
    ring
  unfold loss
  rw [eq]
  refine (abs_add_le _ _).trans ((add_le_add (abs_sum_le_sum_abs _ _) hb).trans ?_)
  rw [← hg, ← sum_add_distrib]
  refine sum_le_sum fun u hu => ?_
  have hco := T17.coeff_bounds (D := D) hn hc up hu
  have hcop : d.Coprime u := Nat.Coprime.of_dvd_right (Nat.mem_divisors.mp hu).1
    (Nat.coprime_prod_right_iff.mpr hs)
  rw [hcop.lcm_eq_mul, abs_mul]
  have h := mul_le_of_le_one_left (abs_nonneg (Ux17.E N (d*u))) hco.1
  by_cases he : u = 1
  · subst u
    simp only [mul_one, g, ↓reduceIte, charge, hmem] at h ⊢
    linarith only [h]
  simp only [g, ite_eq_right he, add_zero]
  by_cases hw : Kernel53.coeff up N c D u = 0
  · rw [hw,abs_zero,zero_mul]
    exact charge_nonneg _ _
  rw [charge, ite_eq_left (inside hn hd hr hD hu (hco.2 hw).le)]
  exact h.trans (le_mul_of_one_le_left (abs_nonneg _) (by norm_num))

private theorem prepend {u : ℕ} (hq : q ∈ small N c)
    (hu : u ∣ modulus (small N (size N q))) : q*u ∣ modulus (small N c) := by
  rw [← before_eq hq] at hu
  refine dvd_trans ?_ (prod_dvd_prod_of_subset _ _ (fun i => i)
    (insert_subset hq (filter_subset (· < q) (small N c))))
  rw [prod_insert (by simp)]
  exact Nat.mul_dvd_mul_left _ hu

private theorem below {u : ℕ} {b : ℝ} (h : b ≤ c)
    (hu : u ∣ modulus (small N b)) : u ∣ modulus (small N c) :=
  hu.trans (prod_dvd_prod_of_subset _ _ (fun i => i) (U09.small_mono N h))

private theorem outside (hq : q ∈ band N s.initial ordinary) (u : ℕ) :
    q*u ∉ divs N s.initial := by
  intro h
  have hd := (dvd_mul_right q u).trans (Nat.mem_divisors.mp h).1
  have hq' := is_prime _ _ q (mem_sdiff.mp hq).1
  apply (mem_sdiff.mp hq).2
  rw [← Nat.primeFactors_prod (is_prime N s.initial)]
  exact Nat.mem_primeFactors.mpr ⟨hq',hd,(prod_pos' _ _).ne'⟩

/-- The base is disjoint from both later generations. Each remaining divisor
is assigned by its largest prime and, when necessary, its second largest. -/
theorem charge_once (hv : Valid N s) (f : ℕ → ℝ) (hf : ∀ m, 0 ≤ f m) :
    (∑ u ∈ (modulus (small N s.initial)).divisors, f u) +
    ((∑ q ∈ band N s.initial ordinary, ∑ u ∈ (modulus (small N (s.cutoff q))).divisors,
        f (q*u)) +
     ∑ q ∈ band N s.initial ordinary, ∑ l ∈ band N (s.cutoff q) (size N q),
       ∑ v ∈ (modulus (small N (size N l))).divisors, f (q*l*v)) ≤
    ∑ u ∈ (modulus (small N ordinary)).divisors, f u := by
  let A := (T07.thirds N s).image (T07.m3 1) ∪ (T07.fourths N s).image (T07.m4 1)
  have ha : ∀ u ∈ A, u ∈ divs N ordinary ∧ u ∉ divs N s.initial := by
    intro u hu
    rcases mem_union.mp hu with h|h
    · obtain ⟨⟨q,v⟩,hx,rfl⟩ := mem_image.mp h
      obtain ⟨hq,hv'⟩ := mem_sigma.mp hx
      simp only [T07.m3,one_mul]
      exact ⟨Nat.mem_divisors.mpr ⟨prepend (mem_sdiff.mp hq).1
        (below (hv.2.2 q hq).2 (Nat.mem_divisors.mp hv').1), (prod_pos' _ _).ne'⟩,
        outside hq v⟩
    · obtain ⟨⟨q,l,v⟩,hx,rfl⟩ := mem_image.mp h
      obtain ⟨hq,hx'⟩ := mem_sigma.mp hx
      obtain ⟨hl,hv'⟩ := mem_sigma.mp hx'
      simp only [T07.m4,one_mul,Nat.mul_assoc]
      exact ⟨Nat.mem_divisors.mpr ⟨prepend (mem_sdiff.mp hq).1
        (prepend (mem_sdiff.mp hl).1 (Nat.mem_divisors.mp hv').1), (prod_pos' _ _).ne'⟩,
        outside hq (l*v)⟩
  have hdis : Disjoint (divs N s.initial) A := disjoint_left.mpr fun u h h' => (ha u h').2 h
  have hsub : divs N s.initial ∪ A ⊆ divs N ordinary := by
    intro u hu
    rcases mem_union.mp hu with h|h
    · exact Nat.mem_divisors.mpr ⟨below hv.2.1 (Nat.mem_divisors.mp h).1,(prod_pos' _ _).ne'⟩
    exact (ha u h).1
  have h := T07.sum_generations (d := 1) Nat.one_pos hv f
  simp only [one_mul] at h
  rw [h, ← sum_union hdis]
  exact sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => hf m

/-- The product recovers its eligible mark, even for different schedules. -/
theorem family_charge {S : Finset (Finset ℕ)} (hS : S ⊆ eligible N k) :
    (∑ t ∈ S, ∑ u ∈ (modulus (small N ordinary)).divisors, charge N (modulus t*u)) ≤
      ∑ m ∈ slice N, 4 * |Ux17.E N m| := by
  let F := fun x : Finset ℕ × ℕ => modulus x.1 * x.2
  let B := S ×ˢ divs N ordinary
  have hinj : Set.InjOn F ↑B := (T02.modulus_mul_injOn N k).mono fun x hx =>
    mem_product.mpr ⟨hS (mem_product.mp hx).1,(mem_product.mp hx).2⟩
  have eq : (∑ x ∈ B, charge N (F x)) = ∑ m ∈ B.image F, charge N m :=
    (sum_image hinj).symm
  rw [← sum_product' S (divs N ordinary) (fun t u => charge N (modulus t*u))]
  refine eq.trans_le ?_
  unfold charge
  rw [← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2) fun _ _ _ => by positivity

abbrev Fourth := ℕ → Finset ℕ

/-- Take every fourth term, or use the empty set to stop after one step. -/
def full (N : ℕ) (s : Schedule) : Fourth :=
  fun q => band N (s.cutoff q) (size N q)

/-- Only retained positive fourth terms need progression estimates. -/
structure Window (N d : ℕ) (s : Schedule) (keep : Fourth) : Prop where
  valid : Valid N s
  base : Fits N d s.initial s.base
  third : ∀ q ∈ band N s.initial ordinary, Fits N (d*q) (s.cutoff q) (s.third q)
  sub : ∀ q ∈ band N s.initial ordinary, keep q ⊆ full N s q
  fourth : ∀ q ∈ band N s.initial ordinary, ∀ l ∈ keep q,
    Fits N (d*q*l) (size N l) (s.fourth q l)

variable {keep : Fourth}

/-- The three signs may be selected independently. -/
def losses (N d : ℕ) (s : Schedule) (keep : Fourth) (b i j : Bool) : ℝ :=
  loss b N d s.initial s.base +
  ((∑ q ∈ band N s.initial ordinary, loss i N (d*q) (s.cutoff q) (s.third q)) +
    ∑ q ∈ band N s.initial ordinary, ∑ l ∈ keep q,
      loss j N (d*q*l) (size N l) (s.fourth q l))

private theorem extend_mul (hs : separated N d c) (hq : q ∈ small N c) :
    separated N (d*q) (size N q) := by
  rw [← (hs _ hq).lcm_eq_mul]
  exact Ideal53.extend hs hq

private theorem prime_coprime (hq : q ∈ small N c) : q.Coprime N :=
  (is_prime _ _ _ hq).coprime_iff_not_dvd.mpr (mem_filter.mp hq).2.2

/-- All errors of one schedule are paid by distinct divisors of the ordinary product. -/
theorem row_loss (hn : threshold ≤ N) (ht : t ∈ eligible N k)
    (hw : Window N (modulus t) s keep) (b i j : Bool) :
    losses N (modulus t) s keep b i j ≤
      ∑ u ∈ (modulus (small N ordinary)).divisors, charge N (modulus t*u) := by
  have hs := T02.eligible_separated ht
  have hd := T02.modulus_pos ht
  have hr := (mem_filter.mp ht).2.symm
  have hv := hw.valid
  refine le_trans ?_ (charge_once hv (fun u => charge N (modulus t*u)) (fun _ => charge_nonneg _ _))
  refine add_le_add (test_loss hn hd hr hv.1 (Ideal53.shrink hs hv.2.1) hw.base b)
    (add_le_add (sum_le_sum fun q hq => ?_) (sum_le_sum fun q hq => ?_))
  · have h := (mem_sdiff.mp hq).1
    have he := Ideal53.shrink (extend_mul hs h) (hv.2.2 q hq).2
    simpa only [Nat.mul_assoc] using test_loss hn (Nat.mul_pos hd (is_prime _ _ _ h).pos)
      (hr.mul_left (prime_coprime h)) (hv.2.2 q hq).1 he (hw.third q hq) i
  · refine le_trans (b := ∑ l ∈ keep q, ∑ v ∈ (modulus (small N (size N l))).divisors,
        charge N (modulus t * (q*l*v))) (sum_le_sum fun l hl => ?_)
        (sum_le_sum_of_subset_of_nonneg (hw.sub q hq) (fun _ _ _ =>
          sum_nonneg fun _ _ => charge_nonneg _ _))
    have h := (mem_sdiff.mp hq).1
    have hl' := hw.sub q hq hl
    have h' := (mem_sdiff.mp hl').1
    have he := extend_mul (extend_mul hs h) h'
    have hp := (hv.2.2 q hq).1.trans_le (mem_band.mp hl').2.2.1
    simpa only [Nat.mul_assoc] using test_loss hn
      (Nat.mul_pos (Nat.mul_pos hd (is_prime _ _ _ h).pos) (is_prime _ _ _ h').pos)
      ((hr.mul_left (prime_coprime h)).mul_left (prime_coprime h')) hp he
      (hw.fourth q hq l hl) j

/-- The BV estimate is independent of the number of marked products. -/
theorem budget : ∀ᶠ N : ℕ in atTop, (∑ m ∈ slice N, 4 * |Ux17.E N m|) ≤ H N / 10^150 := by
  filter_upwards [T09.realAP_small] with N h
  have hc : ∀ m ∈ slice N, 0 ≤ (40:ℝ) ∧ (40:ℝ) ≤ 54 * Weighted.tau m ^ 3 := by
    intro m hm
    have hp : 1 ≤ Weighted.tau m := by
      unfold Weighted.tau
      exact_mod_cast (show 1 ≤ m.divisors.card from card_pos.mpr
        ⟨1,Nat.one_mem_divisors.mpr (Nat.one_le_iff_ne_zero.mp
          (mem_Icc.mp (mem_filter.mp hm).1).1)⟩)
    exact ⟨by norm_num, by linarith only [one_le_pow₀ hp (n:=3)]⟩
  have hu := h (fun _ => 40) hc
  unfold Ux17.E T04.err
  rw [← mul_sum] at hu ⊢
  linarith only [hu]

/-- Absolute AP errors for a fixed key, including the base discrepancy of
every test. The chosen levels and retained fourth terms may vary by mark. -/
theorem complete_errors : ∀ᶠ N : ℕ in atTop, ∀ (k : List ℕ) (S : Finset (Finset ℕ)),
    S ⊆ eligible N k → ∀ (a : Finset ℕ → Schedule) (K : Finset ℕ → Fourth),
    (∀ t ∈ S, Window N (modulus t) (a t) (K t)) → ∀ b i j : Bool,
    (∑ t ∈ S, losses N (modulus t) (a t) (K t) b i j) ≤ H N / 10^150 := by
  filter_upwards [budget, eventually_ge_atTop threshold] with N hb hn k S hS a K hw b i j
  exact (sum_le_sum fun t ht => row_loss hn (hS ht) (hw t ht) b i j).trans
    ((family_charge hS).trans hb)

/-- The signed Euler expression with a selected subset of the positive terms. -/
def estimate (N d : ℕ) (s : Schedule) (keep : Fourth) : ℝ :=
  Ideal53.price false N d s.initial s.base (T09.X N) -
  (∑ q ∈ band N s.initial ordinary,
    Ideal53.price true N (d*q) (s.cutoff q) (s.third q) (T09.X N)) +
  ∑ q ∈ band N s.initial ordinary, ∑ l ∈ keep q,
    Ideal53.price false N (d*q*l) (size N l) (s.fourth q l) (T09.X N)

theorem estimate_full (N d : ℕ) (s : Schedule) :
    estimate N d s (full N s) = Ideal53.buchstab N d s (T09.X N) := rfl

private theorem lower (hn : threshold ≤ N) (he : Even N) (hc : 0 < c) (d : ℕ) (D : ℝ) :
    Ideal53.price false N d c D (T09.X N) - loss false N d c D ≤
      restricted N c (fun _ => 1) d := by
  have h := (Test53.tests hn he hc d D).1
  unfold loss
  linarith only [h, neg_le_abs (test false N d c D (realAP N) -
    Ideal53.price false N d c D (T09.X N))]

private theorem upper (hn : threshold ≤ N) (he : Even N) (hc : 0 < c) (d : ℕ) (D : ℝ) :
    restricted N c (fun _ => 1) d ≤
      Ideal53.price true N d c D (T09.X N) + loss true N d c D := by
  have h := (Test53.tests hn he hc d D).2
  unfold loss
  linarith only [h, le_abs_self (test true N d c D (realAP N) -
    Ideal53.price true N d c D (T09.X N))]

/-- Discarding a fourth term is harmless because its actual count is nonnegative. -/
theorem estimate_lower (hn : threshold ≤ N) (he : Even N) (hs : separated N d ordinary)
    (hw : Window N d s keep) :
    estimate N d s keep - losses N d s keep false true false ≤
      restricted N ordinary (fun _ => 1) d := by
  have hv := hw.valid
  have h3 := sum_le_sum (s := band N s.initial ordinary) fun q hq =>
    upper hn he (hv.2.2 q hq).1 (d*q) (s.third q)
  have h4 : (∑ q ∈ band N s.initial ordinary, ∑ l ∈ keep q,
      (Ideal53.price false N (d*q*l) (size N l) (s.fourth q l) (T09.X N) -
        loss false N (d*q*l) (size N l) (s.fourth q l))) ≤
      ∑ q ∈ band N s.initial ordinary, ∑ l ∈ full N s q,
        restricted N (size N l) (fun _ => 1) (d*q*l) := by
    refine sum_le_sum fun q hq => le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (hw.sub q hq) (fun l _ _ => (V04.restricted_bounds _ (fun _ _ => zero_le_one) _ _).1))
    exact sum_le_sum fun l hl => lower hn he
      ((hv.2.2 q hq).1.trans_le (mem_band.mp (hw.sub q hq hl)).2.2.1) _ _
  have hdecomp : restricted N ordinary (fun _ => 1) d =
      restricted N s.initial (fun _ => 1) d -
      (∑ q ∈ band N s.initial ordinary, restricted N (s.cutoff q) (fun _ => 1) (d*q)) +
      ∑ q ∈ band N s.initial ordinary, ∑ l ∈ full N s q,
        restricted N (size N l) (fun _ => 1) (d*q*l) := by
    rw [exact_decomposition N d s hv]
    refine congrArg₂ (· + ·) (congrArg (_ - ·) (sum_congr rfl fun q hq => ?_))
      (sum_congr rfl fun q hq => sum_congr rfl fun l hl => ?_)
    · rw [(hs q (mem_sdiff.mp hq).1).lcm_eq_mul]
    · have h := (mem_sdiff.mp hq).1
      rw [(hs q h).lcm_eq_mul, (extend_mul hs h l (mem_sdiff.mp hl).1).lcm_eq_mul]
  rw [hdecomp]
  simp only [sum_add_distrib, sum_sub_distrib] at h3 h4
  unfold estimate losses
  linarith only [h3,h4,lower hn he hv.1 d s.base]

/-- Select profitable marks before summation, with one error for the entire key. -/
theorem positive_row : ∀ᶠ N : ℕ in atTop, Even N → ∀ r ∈ Book52.marked, 0 ≤ r.sign →
    ∀ S ⊆ eligible N r.key, ∀ (a : Finset ℕ → Schedule) (K : Finset ℕ → Fourth),
    (∀ t ∈ S, Window N (modulus t) (a t) (K t)) →
    (r.sign:ℝ) * ((∑ t ∈ S, max 0 (estimate N (modulus t) (a t) (K t))) -
      H N / 10^150) ≤ Book52.obs N r := by
  filter_upwards [complete_errors, eventually_ge_atTop threshold] with N hb hn he r hr hp S hS a K hw
  rw [Marked53.exact_obs hr, Scheme53.restrict]
  refine mul_le_mul_of_nonneg_left ?_ (by exact_mod_cast hp)
  have h := hb r.key S hS a K hw false true false
  refine (sub_le_sub_left h _).trans ?_
  rw [← sum_sub_distrib]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hS fun t _ _ =>
    (V04.restricted_bounds _ (fun _ _ => zero_le_one) _ _).1)
  refine sum_le_sum fun t ht => ?_
  rw [sub_le_iff_le_add, max_le_iff]
  refine ⟨add_nonneg (V04.restricted_bounds _ (fun _ _ => zero_le_one) _ _).1 ?_,
    sub_le_iff_le_add.mp (estimate_lower hn he (T02.eligible_separated (hS ht)) (hw t ht))⟩
  unfold losses loss
  exact add_nonneg (abs_nonneg _) (add_nonneg (sum_nonneg fun _ _ => abs_nonneg _)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _))

/-- The largest real input level permitted by the product condition. -/
def radius (N d : ℕ) : ℝ := (N:ℝ)^(0.499899:ℝ) / d

theorem fits_radius (hn : threshold ≤ N) (hd : 0 < d)
    (h : size N d + c ≤ 0.499899) : Fits N d c (radius N d) := by
  have hp : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N from above hn)
  have hN := zero_lt_one.trans hp
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  unfold Fits Kernel53.level Core53.z radius
  rw [mul_max_of_nonneg _ _ hd'.le, max_le_iff, mul_div_cancel₀ _ hd'.ne']
  refine ⟨?_,le_rfl⟩
  rw [← log_le_log_iff (by positivity) (by positivity), log_mul hd'.ne' (by positivity),
    log_rpow hN, log_rpow hN]
  have hu := (div_le_iff₀ (log_pos hp)).mp (le_sub_iff_add_le.mpr h)
  linarith only [hu]

/-- Spend a quarter of the remaining exponent on the third cutoff, unless
the prime itself is smaller. This leaves room for a positive fourth test. -/
def adaptive (N d : ℕ) : Schedule where
  initial := 0.03
  cutoff q := min (size N q) ((0.499899 - size N (d*q)) / 4)
  base := radius N d
  third q := radius N (d*q)
  fourth q l := radius N (d*q*l)

/-- Discard fourth terms outside the BV range or with negative Euler price. -/
def retain (N d : ℕ) : Fourth := fun q =>
  (full N (adaptive N d) q).filter fun l =>
    Fits N (d*q*l) (size N l) (radius N (d*q*l)) ∧
    0 ≤ Ideal53.price false N (d*q*l) (size N l) (radius N (d*q*l)) (T09.X N)

theorem adaptive_window (hn : threshold ≤ N) (hd : 0 < d)
    (h : size N d ≤ 0.499899 - ordinary) :
    Window N d (adaptive N d) (retain N d) := by
  have ho : 0.03 ≤ ordinary := by norm_num [ordinary]
  have hx (q : ℕ) (hq : q ∈ band N (adaptive N d).initial ordinary) :
      0 < q ∧ 0.03 ≤ size N q ∧ size N (d*q) < 0.499899 := by
    have hp := (is_prime _ _ _ (mem_sdiff.mp hq).1).pos
    have heq : size N (d*q) = size N d + size N q := by
      unfold size
      rw [Nat.cast_mul,log_mul (by positivity) (by positivity),add_div]
    exact ⟨hp,(mem_band.mp hq).2.2.1, by linarith only [heq,h,(mem_band.mp hq).2.2.2]⟩
  refine ⟨⟨by norm_num [adaptive],ho,?_⟩,fits_radius hn hd ?_,?_,?_,?_⟩
  · intro q hq
    obtain ⟨_,h1,h2⟩ := hx q hq
    exact ⟨lt_min (by linarith only [h1]) (by linarith only [h2]), min_le_left _ _⟩
  · change size N d + 0.03 ≤ 0.499899
    linarith only [ho,h]
  · intro q hq
    obtain ⟨h0,_,h2⟩ := hx q hq
    apply fits_radius hn (Nat.mul_pos hd h0)
    exact le_trans (add_le_add le_rfl (min_le_right _ _)) (by linarith only [h2])
  · exact fun _ _ => filter_subset _ _
  · exact fun _ _ _ hl => (mem_filter.mp hl).2.1

/-- Use every eligible product up to the actual modulus cutoff. -/
def supported (N : ℕ) (k : List ℕ) :=
  (eligible N k).filter fun t => size N (modulus t) ≤ 0.499899 - ordinary

def credit (N : ℕ) (t : Finset ℕ) := max 0
  (estimate N (modulus t) (adaptive N (modulus t)) (retain N (modulus t)))

theorem supported_lower : ∀ᶠ N : ℕ in atTop, Even N → ∀ r ∈ Book52.marked, 0 ≤ r.sign →
    (r.sign:ℝ) * ((∑ t ∈ supported N r.key, credit N t) - H N / 10^150) ≤ Book52.obs N r := by
  filter_upwards [positive_row, eventually_ge_atTop threshold] with N hb hn he r hr hp
  exact hb he r hr hp (supported N r.key) (filter_subset _ _)
    (fun t => adaptive N (modulus t)) (fun t => retain N (modulus t))
    (fun _ ht => adaptive_window hn (T02.modulus_pos (mem_filter.mp ht).1) (mem_filter.mp ht).2)

/-- Four keys need an individual support check. -/
def exceptions : List (List ℕ) := [[7,10],[8,10],[6,11],[0,0,0,1]]

def covered := Ux16.blocked.filter fun k => decide (k ∉ exceptions)

theorem covered_count : covered.length = 37 := by
  rw [covered,Ux16.blocked_keys]
  decide +kernel

private theorem covered_cap : ∀ k ∈ covered, T16.cost T16.upper k * 1000 ≤ 408 * 91920000 := by
  rw [covered,Ux16.blocked_keys]
  decide +kernel

theorem supported_eq {r : Tables.Row} (hr : r ∈ Book52.marked) (hk : r.key ∈ covered) :
    supported N r.key = eligible N r.key := by
  have hu : (T16.cost T16.upper r.key:ℝ) * 1000 ≤ 408 * 91920000 := by
    exact_mod_cast covered_cap r.key hk
  apply filter_true_of_mem
  intro t ht
  change log (modulus t) / log N ≤ 0.499899 - ordinary
  unfold ordinary
  linarith only [hu, (T16.log_bounds hr ht).2]

/-- No level or schedule assumptions remain on these 37 blocked keys. -/
theorem covered_lower : ∀ᶠ N : ℕ in atTop, Even N → ∀ r ∈ Book52.marked, 0 ≤ r.sign →
    r.key ∈ covered →
    (r.sign:ℝ) * ((∑ t ∈ eligible N r.key, credit N t) - H N / 10^150) ≤ Book52.obs N r := by
  filter_upwards [supported_lower] with N hb he r hr hp hk
  rw [← supported_eq hr hk]
  exact hb he r hr hp


end Article169.BL18
