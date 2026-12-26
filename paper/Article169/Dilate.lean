import Article169.X03
import Article169.X07
import Article169.V12

/-! Dilate the squarefree product by odd squares. Disjointness allows
the same odd harmonic sum to control all the dilates simultaneously. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped Classical
namespace Article169.Dilate
open Finset Sift Real Moment Joint

theorem shift {d j : ℕ} (hd : 0 < d) (hj : j ∈ X07.J) (a : ℝ) :
    (2*a-log d) * (1/(d:ℝ)) * (1/(j:ℝ)^2) ≤ ramp (2*a+320) (d*j^2) := by
  obtain ⟨_,hp,h⟩ := X07.spec j hj
  unfold ramp gap
  rw [Nat.cast_mul,Nat.cast_pow, log_mul (by positivity) (by positivity), log_pow]
  rw [show (2*a-log d) * (1/(d:ℝ)) * (1/(j:ℝ)^2) =
      (2*a-log d) / (d * (j:ℝ)^2) by ring]
  refine div_le_div_of_nonneg_right (le_trans ?_ (le_max_left _ _)) (by positivity)
  norm_num
  linarith only [h]

theorem amplified (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (ho : 2 ∉ s)
    (a : ℝ) (ha : 1000 ≤ a) (h : ∑ p ∈ s, log p / (p+1) ≤ a) :
    123/100 * mass s ≤ a + 400 := by
  have pos : 0 < a := by linarith only [ha]
  have ht (t : Finset ℕ) (ht : t ∈ s.powerset) :
      0 < modulus t ∧ Odd (modulus t) := by
    have hm := mp (fun p hp => hs p (mem_powerset.mp ht hp))
    refine ⟨hm, Nat.not_even_iff_odd.mp fun he => ?_⟩
    have hw := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,even_iff_two_dvd.mp he,hm.ne'⟩
    rw [show (modulus t).primeFactors = t from Nat.primeFactors_prod
      (fun p hp => hs p (mem_powerset.mp ht hp))] at hw
    exact ho (mem_powerset.mp ht hw)
  let f (z : Finset ℕ × ℕ) := modulus z.1 * z.2^2
  have odd : ∀ n ∈ (s.powerset ×ˢ X07.J).image f, Odd n := by
    intro n hn
    obtain ⟨⟨t,j⟩,hz,rfl⟩ := mem_image.mp hn
    obtain ⟨h₁,h₂⟩ := mem_product.mp hz
    exact (ht t h₁).2.mul ((X07.spec j h₂).1.pow)
  have u := odd_sum (show 0 ≤ 2*a+320 by positivity) _ odd
  rw [sum_image (X03.inj s X07.J hs fun j hj => (X07.spec j hj).2.1),sum_product] at u
  have hh : (∑ t ∈ s.powerset, (2*a - log (modulus t))*recip t) *
        (∑ j ∈ X07.J, 1/(j:ℝ)^2) ≤
      ∑ t ∈ s.powerset, ∑ j ∈ X07.J, ramp (2*a+320) (modulus t*j^2) := by
    rw [sum_mul]
    refine sum_le_sum fun t hh => ?_
    rw [mul_sum]
    exact sum_le_sum fun j hj => shift (ht t hh).1 hj a
  simp only [sub_mul,sum_sub_distrib,← mul_sum,← mass_expand,moment s hs] at hh
  have hm : 0 ≤ mass s := by unfold mass; positivity
  have low : mass s * a ≤ 2 * a * mass s - mass s * (∑ p ∈ s, log p / (p+1)) := by
    linarith only [mul_le_mul_of_nonneg_left h hm]
  have mult := mul_le_mul low X07.gain (by norm_num) ((mul_nonneg hm pos.le).trans low)
  apply le_of_mul_le_mul_left _ pos
  dsimp [f] at u
  linarith only [ha,u,hh,mult]

theorem density {N : ℕ} (hn : threshold ≤ N) (he : Even N) :
    (11361:ℝ)/1000 * CN N / log N ≤ Q11.density (small N ordinary) := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hp := spec he
  have h := amplified _ (fun p h => (hp p h).1) (fun h => (lt_irrefl 2) (hp 2 h).2)
    _ (by unfold ordinary; linarith only [Sector.at_tower hn]) (small_moment hn he)
  unfold ordinary at h
  have hd := positive_density he ordinary
  rw [div_le_iff₀ hl]
  have hb : (11361:ℝ)/1000 * ((100/1149:ℝ)*log N + 4 + 400) ≤
      123/100 * ((8039:ℝ)/10000 * log N) := by linarith only [Sector.at_tower hn]
  have h₁ := normalize_sharp he
  have h₂ := mul_le_mul_of_nonneg_right h hd.le
  have h₃ := mul_le_mul_of_nonneg_right hb hd.le
  linarith only [h₁,h₂,h₃]

theorem main_bound {N : ℕ} (hn : threshold ≤ N) (he : Even N) :
    (1884019:ℝ)/10000 * H N < principal N := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have h₁ := mul_le_mul_of_nonneg_left (density hn he)
    (show 0 ≤ (92129:ℝ)/100000 * N / log N by positivity)
  have h₂ := mul_lt_mul_of_pos_right (V12.pool_lower hn) (positive_density he ordinary)
  have hid : (92129 : ℝ) / 100000 * N / log N * (11361/1000 * CN N / log N) =
      92129/100000 * (11361/1000 * H N) := by unfold H; ring
  unfold principal
  linarith only [h₁,h₂,hid,P13.hpos (above hn)]

theorem pooled_of_deficit {N : ℕ} (hn : threshold ≤ N) (he : Even N) {er : ℝ}
    (h : deficit N ≤ (940555/10000 + 18*er)*H N) : Pooled N er := by
  apply (criterion N er).mpr
  have hr : R < (943464:ℝ)/10000 := by norm_num [R]
  linarith only [main_bound hn he, h, mul_lt_mul_of_pos_right hr (P13.hpos (above hn))]

end Article169.Dilate
