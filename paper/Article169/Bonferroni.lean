import Article169.Progressions

noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Article169.Bonferroni
open Sift Tables Budget

/-- Delete or include a prime, with at most k inclusions. -/
def alt : List ℕ → ℕ → (List ℕ → ℝ) → ℝ
  | [], _, f => f []
  | _ :: _, 0, f => f []
  | q :: qs, k+1, f => alt qs (k+1) f - alt qs k (fun d => f (q::d))

def atom (m : ℕ) (v : ℝ) (ds : List ℕ) :=
  if ∀ q ∈ ds, q ∣ m then v else 0

def avoid (m : ℕ) (qs : List ℕ) (v : ℝ) :=
  if ∀ q ∈ qs, ¬q ∣ m then v else 0

theorem zero (qs : List ℕ) (k : ℕ) : alt qs k (fun _ => 0) = 0 := by
  induction qs generalizing k with
  | nil => simp [alt]
  | cons q qs ih => cases k <;> simp [alt,ih]

theorem sign (m : ℕ) (v : ℝ) (hv : 0 ≤ v) (qs : List ℕ) (k : ℕ) :
    0 ≤ (-1:ℝ)^k * (alt qs k (atom m v) - avoid m qs v) := by
  induction qs generalizing k with
  | nil => simp [alt,atom,avoid]
  | cons q qs ih =>
    cases k with
    | zero =>
      rw [alt]
      have h : atom m v [] = v := by simp [atom]
      rw [h, pow_zero,one_mul]
      unfold avoid
      split <;> simp [hv]
    | succ k =>
      rw [alt]
      by_cases h : q ∣ m
      · have e : (fun ds => atom m v (q::ds)) = atom m v := by
          funext ds
          simp [atom,h]
        have hz : avoid m (q::qs) v = 0 := by simp [avoid,h]
        rw [e,hz]
        have he := ih (k+1)
        rw [pow_succ] at he ⊢
        linarith only [he,ih k]
      · have e : (fun ds => atom m v (q::ds)) = fun _ => 0 := by
          funext ds
          simp [atom,h]
        have he : avoid m (q::qs) v = avoid m qs v := by simp [avoid,h]
        rw [e,zero,sub_zero,he]
        exact ih _

theorem full (m : ℕ) (v : ℝ) (qs : List ℕ) (k : ℕ) (hk : qs.length ≤ k) :
    alt qs k (atom m v) = avoid m qs v := by
  induction qs generalizing k with
  | nil => simp [alt,atom,avoid]
  | cons q qs ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      rw [List.length_cons] at hk
      rw [alt,ih (k+1) (by omega)]
      by_cases h : q ∣ m
      · have e : (fun ds => atom m v (q::ds)) = atom m v := by
          funext ds
          simp [atom,h]
        rw [e,ih k (by omega)]
        simp [avoid,h]
      · have e : (fun ds => atom m v (q::ds)) = fun _ => 0 := by
          funext ds
          simp [atom,h]
        rw [e,zero]
        simp [avoid,h]

theorem distribute (qs : List ℕ) (k : ℕ) (u : Finset ℕ) (f : ℕ → List ℕ → ℝ) :
    alt qs k (fun ds => ∑ i ∈ u, f i ds) = ∑ i ∈ u, alt qs k (f i) := by
  induction qs generalizing k f with
  | nil => simp [alt]
  | cons q qs ih =>
    cases k with
    | zero => simp [alt]
    | succ k =>
      simp only [alt,Finset.sum_sub_distrib]
      rw [ih (k+1) f, ih k (fun i ds => f i (q::ds))]

/-- Every leaf uses one residue class modulo a product of sieve primes. -/
def approx (N : ℕ) (s : Finset ℕ) (k : ℕ) (w : ℕ → ℝ) : ℝ :=
  alt s.toList k (fun ds => ap N w (modulus (ds.toFinset ∩ s)))

theorem eval (N : ℕ) (s : Finset ℕ) (hs : ∀ q ∈ s, q.Prime) (k : ℕ) (w : ℕ → ℝ) :
    approx N s k w =
      ∑ p ∈ pool N, alt s.toList k (atom (N-p) (w p)) := by
  have congr_sub (qs : List ℕ) (k : ℕ) (f g : List ℕ → ℝ)
      (h : ∀ ds, (∀ q ∈ ds, q ∈ qs) → f ds = g ds) : alt qs k f = alt qs k g := by
    induction qs generalizing k f g with
    | nil => exact h [] (by simp)
    | cons q qs ih =>
      cases k with
      | zero => exact h [] (by simp)
      | succ k =>
        rw [alt,alt]
        apply congrArg₂ (· - ·)
        · exact ih _ _ _ fun ds hd => h ds (fun r hr => List.mem_cons_of_mem _ (hd r hr))
        · exact ih _ _ _ fun ds hd => h (q::ds) (by
            intro r hr
            rcases List.mem_cons.mp hr with he|he
            · exact List.mem_cons.mpr (Or.inl he)
            · exact List.mem_cons_of_mem _ (hd _ he))
  unfold approx
  rw [← distribute _ _ _ (fun p => atom (N-p) (w p))]
  apply congr_sub
  intro ds hd
  have sub : ds.toFinset ⊆ s := fun q h => Finset.mem_toList.mp (hd q (List.mem_toFinset.mp h))
  rw [Finset.inter_eq_left.mpr sub]
  unfold ap
  refine Finset.sum_congr rfl ?_
  intro p hp
  have hl := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  have hm : (∀ q ∈ ds, q ∣ N-p) ↔ p ≡ N [MOD modulus ds.toFinset] := by
    rw [← Q10.dvd_sub_iff_modEq hl.le]
    unfold modulus
    rw [← Q10.forall_dvd_iff_prod_dvd _ _ (fun q h => hs q (sub h))]
    simp only [List.mem_toFinset]
  unfold atom
  simp only [hm]

theorem parity (N : ℕ) (c : ℝ) (k : ℕ) (w : ℕ → ℝ)
    (hw : ∀ p ∈ pool N, 0 ≤ w p) :
    0 ≤ (-1:ℝ)^k * (approx N (small N c) k w - sumAP N (small N c) w) := by
  rw [eval _ _ (is_prime N c),expand _ _ _ (is_prime N c),← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_nonneg
  intro p hp
  simpa only [avoid,Finset.mem_toList,indicator,ite_mul,one_mul,zero_mul]
    using sign (N-p) (w p) (hw p hp) (small N c).toList k

theorem saturation (N : ℕ) (c : ℝ) (k : ℕ) (w : ℕ → ℝ) (hk : (small N c).card ≤ k) :
    approx N (small N c) k w = sumAP N (small N c) w := by
  rw [eval _ _ (is_prime N c),expand _ _ _ (is_prime N c)]
  refine Finset.sum_congr rfl ?_
  intro p _
  rw [full _ _ _ _ (by simpa using hk)]
  simp only [avoid, Finset.mem_toList,indicator,ite_mul,one_mul,zero_mul]

def lower (N : ℕ) (c : ℝ) (k : ℕ) (w : ℕ → ℝ) : ℝ :=
  approx N (small N c) (2*k+1) (fun p => max (w p) 0) -
  approx N (small N c) (2*k) (fun p => max (-(w p)) 0)

theorem lower_le (N : ℕ) (c : ℝ) (k : ℕ) (w : ℕ → ℝ) :
    lower N c k w ≤ sumAP N (small N c) w := by
  have a := parity N c (2*k+1) (fun p => max (w p) 0) (fun _ _ => le_max_right _ _)
  have b := parity N c (2*k) (fun p => max (-w p) 0) (fun _ _ => le_max_right _ _)
  have h : sumAP N (small N c) w =
      sumAP N (small N c) (fun p => max (w p) 0) -
      sumAP N (small N c) (fun p => max (-w p) 0) := by
    simp only [expand _ _ _ (is_prime N c),← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [← mul_sub]
    congr 1
    grind
  rw [pow_succ,pow_mul] at a
  rw [pow_mul] at b
  norm_num at a b
  unfold lower
  linarith only [a,b,h]

theorem per_row {N : ℕ} (hn : threshold ≤ N) (r : Row) (hr : r ∈ rows) (k : ℕ) :
    lower N ordinary k (weight N r) - H N / 10^100 ≤ rowSum N r := by
  have h := abs_le.mp (row_error hn r hr)
  linarith only [h.1,lower_le N ordinary k (weight N r)]
end Article169.Bonferroni
