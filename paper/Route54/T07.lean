import Route53.Ideal53

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Article169.T07
open Finset Sift V04 Kernel53

variable {N d p q r l m u v : ℕ} {a b : ℝ} {s : Schedule}

private theorem mem_small (hp : p.Prime) (h : p ∣ modulus (small N a)) :
    p ∈ small N a := by
  have hpos : 0 < modulus (small N a) := prod_pos fun i hi => (is_prime N a i hi).pos
  rw [← Nat.primeFactors_prod (is_prime N a)]
  exact Nat.mem_primeFactors.mpr ⟨hp,h,hpos.ne'⟩

private theorem largest (hq : q ∈ small N a) (hu : u ∣ modulus (small N (size N q)))
    (hp : p.Prime) (h : p ∣ q*u) : p ≤ q := by
  rcases hp.dvd_mul.mp h with h | h
  · exact Nat.le_of_dvd (is_prime N a q hq).pos h
  · have hm := mem_small hp (h.trans hu)
    rw [← before_eq hq] at hm
    exact (mem_filter.mp hm).2.le

/-- Cancel the fixed factor and recover the largest prime and the residual divisor. -/
theorem recover (hd : 0 < d) (hq : q ∈ small N a) (hr : r ∈ small N b)
    (hu : u ∣ modulus (small N (size N q))) (hv : v ∣ modulus (small N (size N r)))
    (he : d*q*u = d*r*v) : q = r ∧ u = v := by
  have h : q*u = r*v := Nat.mul_left_cancel hd (by simpa only [Nat.mul_assoc] using he)
  have eq : q = r := le_antisymm
    (largest hr hv (is_prime N a q hq) (h ▸ dvd_mul_right q u))
    (largest hq hu (is_prime N b r hr) (h.symm ▸ dvd_mul_right r v))
  subst r
  exact ⟨rfl, Nat.mul_left_cancel (is_prime N a q hq).pos h⟩

private theorem prepend (hl : l ∈ small N a) (hu : u ∣ modulus (small N (size N l))) :
    l*u ∣ modulus (small N a) := by
  rw [← before_eq hl] at hu
  refine dvd_trans ?_ (prod_dvd_prod_of_subset _ _ (fun i => i)
    (insert_subset hl (filter_subset (· < l) (small N a))))
  rw [prod_insert (by simp)]
  exact Nat.mul_dvd_mul_left _ hu

private theorem shrink (h : a ≤ b) (hu : u ∣ modulus (small N a)) :
    u ∣ modulus (small N b) :=
  hu.trans (prod_dvd_prod_of_subset _ _ (fun i => i) (U09.small_mono N h))

theorem third_unique (hd : 0 < d) (hs : Valid N s)
    (hq : q ∈ band N s.initial ordinary) (hr : r ∈ band N s.initial ordinary)
    (hu : u ∣ modulus (small N (s.cutoff q))) (hv : v ∣ modulus (small N (s.cutoff r)))
    (he : d*q*u = d*r*v) : q = r ∧ u = v :=
  recover hd (mem_sdiff.mp hq).1 (mem_sdiff.mp hr).1
    (shrink (hs.2.2 q hq).2 hu) (shrink (hs.2.2 r hr).2 hv) he

/-- The fourth generation needs only the two strict upper endpoints. -/
theorem fourth_unique (hd : 0 < d)
    (hq : q ∈ band N s.initial ordinary) (hr : r ∈ band N s.initial ordinary)
    (hl : l ∈ band N (s.cutoff q) (size N q)) (hm : m ∈ band N (s.cutoff r) (size N r))
    (hu : u ∣ modulus (small N (size N l))) (hv : v ∣ modulus (small N (size N m)))
    (he : d*q*l*u = d*r*m*v) : q = r ∧ l = m ∧ u = v := by
  have hh := (mem_sdiff.mp hq).1
  have h := (recover hd hh (mem_sdiff.mp hr).1
    (prepend (mem_sdiff.mp hl).1 hu) (prepend (mem_sdiff.mp hm).1 hv)
    (by simpa only [Nat.mul_assoc] using he)).1
  subst r
  exact ⟨rfl, recover (Nat.mul_pos hd (is_prime N ordinary q hh).pos)
    (mem_sdiff.mp hl).1 (mem_sdiff.mp hm).1 hu hv he⟩

theorem third_ne_fourth (hd : 0 < d) (hs : Valid N s)
    (hq : q ∈ band N s.initial ordinary) (hr : r ∈ band N s.initial ordinary)
    (hm : m ∈ band N (s.cutoff r) (size N r))
    (hu : u ∣ modulus (small N (s.cutoff q))) (hv : v ∣ modulus (small N (size N m))) :
    d*q*u ≠ d*r*m*v := by
  intro he
  obtain ⟨rfl,rfl⟩ := recover hd (mem_sdiff.mp hq).1 (mem_sdiff.mp hr).1
    (shrink (hs.2.2 q hq).2 hu) (prepend (mem_sdiff.mp hm).1 hv)
    (by simpa only [Nat.mul_assoc] using he)
  exact (mem_sdiff.mp hm).2 (mem_small (is_prime _ _ _ (mem_sdiff.mp hm).1)
    ((dvd_mul_right m v).trans hu))

theorem eligible_pos {k : List ℕ} {t : Finset ℕ} (ht : t ∈ Scheme53.eligible N k) :
    0 < modulus t := by
  have hc := (mem_filter.mp (mem_filter.mp ht).1).1
  refine prod_pos fun p hp => ?_
  have h := mem_powerset.mp (mem_filter.mp hc).1 hp
  exact (mem_filter.mp (mem_filter.mp h).1).2.pos

def thirds (N : ℕ) (s : Schedule) :=
  (band N s.initial ordinary).sigma fun q => (modulus (small N (s.cutoff q))).divisors

def fourths (N : ℕ) (s : Schedule) :=
  (band N s.initial ordinary).sigma fun q =>
    (band N (s.cutoff q) (size N q)).sigma fun l => (modulus (small N (size N l))).divisors

def m3 (d : ℕ) (x : Σ _ : ℕ, ℕ) := d*x.1*x.2
def m4 (d : ℕ) (x : Σ _ : ℕ, Σ _ : ℕ, ℕ) := d*x.1*x.2.1*x.2.2

theorem third_inj (hd : 0 < d) (hs : Valid N s) :
    Set.InjOn (m3 d) ↑(thirds N s) := by
  rintro ⟨q,u⟩ hx ⟨r,v⟩ hy he
  obtain ⟨hq,hu⟩ := mem_sigma.mp hx
  obtain ⟨hr,hv⟩ := mem_sigma.mp hy
  obtain ⟨rfl,rfl⟩ := third_unique hd hs hq hr
    (Nat.mem_divisors.mp hu).1 (Nat.mem_divisors.mp hv).1 he
  rfl

theorem fourth_inj (hd : 0 < d) (N : ℕ) (s : Schedule) :
    Set.InjOn (m4 d) ↑(fourths N s) := by
  rintro ⟨q,l,u⟩ hx ⟨r,m,v⟩ hy he
  simp only [mem_coe, fourths, mem_sigma, Nat.mem_divisors] at hx hy
  obtain ⟨rfl,rfl,rfl⟩ := fourth_unique hd hx.1 hy.1 hx.2.1 hy.2.1 hx.2.2.1 hy.2.2.1 he
  rfl

theorem disjoint_images (hd : 0 < d) (hs : Valid N s) :
    Disjoint ((thirds N s).image (m3 d)) ((fourths N s).image (m4 d)) := by
  refine disjoint_left.mpr fun n hn hn' => ?_
  obtain ⟨⟨q,u⟩,hx,rfl⟩ := mem_image.mp hn
  obtain ⟨⟨r,m,v⟩,hy,he⟩ := mem_image.mp hn'
  simp only [thirds, fourths, mem_sigma, Nat.mem_divisors] at hx hy
  exact third_ne_fourth hd hs hx.1 hy.1 hy.2.1 hx.2.1 hy.2.2.1 he.symm

/-- The two generations count each modulus in their union exactly once. -/
theorem sum_generations (hd : 0 < d) (hs : Valid N s) (f : ℕ → ℝ) :
    (∑ q ∈ band N s.initial ordinary, ∑ u ∈ (modulus (small N (s.cutoff q))).divisors,
      f (d*q*u)) +
    (∑ q ∈ band N s.initial ordinary, ∑ l ∈ band N (s.cutoff q) (size N q),
      ∑ v ∈ (modulus (small N (size N l))).divisors, f (d*q*l*v)) =
    ∑ n ∈ (thirds N s).image (m3 d) ∪ (fourths N s).image (m4 d), f n := by
  rw [sum_union (disjoint_images hd hs), sum_image (third_inj hd hs),
    sum_image (fourth_inj hd N s)]
  simp only [thirds, fourths, sum_sigma, m3, m4]

/-- Restricting to any finite window of moduli costs no multiplicity factor. -/
theorem sum_window_le (hd : 0 < d) (hs : Valid N s) (T : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ n ∈ T, 0 ≤ f n) :
    (∑ q ∈ band N s.initial ordinary,
      ∑ u ∈ (modulus (small N (s.cutoff q))).divisors with d*q*u ∈ T, f (d*q*u)) +
    (∑ q ∈ band N s.initial ordinary, ∑ l ∈ band N (s.cutoff q) (size N q),
      ∑ v ∈ (modulus (small N (size N l))).divisors with d*q*l*v ∈ T, f (d*q*l*v))
      ≤ ∑ n ∈ T, f n := by
  simp only [sum_filter]
  rw [sum_generations hd hs (fun n => if n ∈ T then f n else 0), ← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2) (fun n h _ => hf n h)

end Article169.T07
