import Band88
/-! Charge only those cells which can contain a product below the
requested logarithmic cutoff. The indicator belongs to the summand
because the grid covers more than the selected portion. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
open scoped Classical
namespace Article169.Prefix88
open Finset Real A88N15
open C86N05 (partners)
open V04 (size)
open private Article169.A88N15.partner_scaled Article169.A88N15.unit_scaled
  Article169.A88N15.identify from A88N15
variable {N p k : ℕ}

def active (N k : ℕ) := (full N).filter fun m => size N m < (k:ℝ)/1000000
def quote (k i j : ℕ) := if Z j < k then billW i j else 0
def cut (N k : ℕ) := portion N (active N k)

theorem vol (hn : threshold ≤ N) (k : ℕ) :
    volume N (active N k) ≤ (grid (quote k):ℝ) / 10^12 * ((N:ℝ)/log N) := by
  have hd : 0 ≤ (N:ℝ)/log N := div_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)
  rw [volume_eq,active,sum_filter]
  refine grid_bound (w:=quote k) hn (Subset.refl _) (fun m => ?_) hd ?_
  · split
    · exact mul_nonneg (unit_nonneg N m) (Nat.cast_nonneg _)
    exact le_rfl
  intro i hi j hj m hm
  split
  next hm' =>
    have hk : Z j < k := by
      have hj' : z j ≤ size N m := (support hm).2.2.1
      unfold z at hj'
      exact_mod_cast (show (Z j:ℝ) < k by linarith only [hj',hm'])
    rw [quote,ite_eq_left hk]
    have h := mul_le_mul_of_nonneg_left (Article169.A88N15.partner_scaled hn hj hm) (unit_nonneg N m)
    have h' := mul_le_mul_of_nonneg_right (Article169.A88N15.unit_scaled hi hm)
      (mul_nonneg hd (inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) m)))
    linarith only [h,h']
  rw [mul_zero]
  positivity

theorem charge (hn : threshold ≤ N) (he : Even N) (k : ℕ) :
    Cut87.bill N (cut N k) ≤
      (8.001617522 * ((grid (quote k):ℝ) / 10^12) + 1/10^99) * H N := by
  have h := mul_le_mul_of_nonneg_left (vol hn k) (Band88.rate_nn N)
  rw [Band88.to_H] at h
  have ha : active N k ⊆ full N := filter_subset _ _
  unfold cut
  linarith only [Band88.switch_bill hn he (Band88.admissible hn ha),h]

theorem exact_cut (hn : threshold ≤ N) (ht : p ∈ triples N) (hk : k ≤ 500000) :
    p ∈ cut N k ↔ size N (firstTwo (N-p)) < (k:ℝ)/1000000 := by
  refine ⟨fun hp => (mem_filter.mp (mem_filter.mp hp).2).2,fun h => ?_⟩
  refine mem_filter.mpr ⟨ht,mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨_,_,r,s,t,hr,hs,htt,hrs,hst,e,hl,hu,hsl,_⟩ := factors hn ht
  have pr := (mem_filter.mp hr).2
  have ps := (mem_filter.mp hs).2
  have pt := (mem_filter.mp htt).2
  have hm : firstTwo (N-p) = r*s := congrArg Prod.fst
    (Article169.A88N15.identify pr ps pt hrs hst e)
  rw [hm] at h ⊢
  rw [size,Nat.cast_mul,log_mul (Nat.cast_pos.mpr pr.pos).ne'
    (Nat.cast_pos.mpr ps.pos).ne',add_div] at h
  have hN := (Nat.le_mul_of_pos_right (r*s) pt.pos).trans (e.trans_le (Nat.sub_le N p))
  have hc : (k:ℝ) ≤ 500000 := by exact_mod_cast hk
  refine mem_products.mpr ⟨r,s,hr,hs,hl,hu.le,hsl,by linarith only [hl,hsl],?_,hN,rfl⟩
  unfold size
  linarith only [h,hc]

set_option maxHeartbeats 115000000 in
theorem price350 : grid (quote 350000) ≤ 9659155611 := by decide +kernel

theorem below350 (hn : threshold ≤ N) (he : Even N) :
    Cut87.bill N (cut N 350000) ≤ 0.077288868784702216 * H N := by
  refine (charge hn he 350000).trans (mul_le_mul_of_nonneg_right ?_ (P13.hpos (above hn)).le)
  have h : (grid (quote 350000):ℝ) ≤ 9659155611 := by exact_mod_cast price350
  linarith only [h]

#print axioms exact_cut
#print axioms below350
end Article169.Prefix88
