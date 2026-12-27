import Small80

/-! Invert the *signed* sums of primitive projections at the actual
residue N. All lower moduli are divisors of moduli in the original
slice. This avoids a pointwise hypothesis in every residue class. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 700000
open scoped Classical
namespace Article169.Invert80
open Real Finset Wider51 A80N05 LeanLab.PNTPort
variable {N q d : ℕ} {x y E : ℝ}

def block (N : ℕ) (x : ℝ) (d : ℕ) : ℝ :=
  (if d = 1 then Chebyshev.psi x - x else 0) +
    ∑ p ∈ (packet (capN N)).filter (fun p => p.1 = d), proj x N p

def cut (N : ℕ) (x : ℝ) (q : ℕ) : ℝ :=
  Chebyshev.psi x - x +
    ∑ p ∈ (atMod (capN N) q).filter (fun p => (p.1:ℝ) ≤ Large80.bound x), proj x N p

def lower (N : ℕ) (x : ℝ) :=
  (Wider51.slice N).filter fun d : ℕ => (d:ℝ) ≤ Large80.bound x

theorem down (hq : q ∈ lower N x) (hd : d ∣ q) : d ∈ lower N x := by
  obtain ⟨hq,hu⟩ := mem_filter.mp hq
  exact mem_filter.mpr ⟨A76N12.down hq hd,
    (Nat.cast_le.mpr (Nat.le_of_dvd (mem_Icc.mp (mem_filter.mp hq).1).1 hd)).trans hu⟩

theorem group (_hq : q ∈ slice N) (x : ℝ) (s : Finset ℕ)
    (hs : s ⊆ q.divisors) (h1 : 1 ∈ s) :
    ∑ d ∈ s, block N x d =
      Chebyshev.psi x - x +
        ∑ p ∈ (atMod (capN N) q).filter (fun p => p.1 ∈ s), proj x N p := by
  unfold block
  rw [sum_add_distrib,sum_ite_eq' _ 1,ite_eq_left h1]
  congr 1
  let t := (atMod (capN N) q).filter (fun p => p.1 ∈ s)
  have ht : ∀ p ∈ t, p.1 ∈ s := fun p hp => (mem_filter.mp hp).2
  rw [← sum_fiberwise_of_maps_to (g:=fun p : Pair => p.1) ht (proj x N)]
  refine sum_congr rfl fun d hd => sum_congr ?_ fun _ _ => rfl
  have hdiv := (Nat.mem_divisors.mp (hs hd)).1
  ext p
  simp only [t,atMod,mem_filter]
  exact ⟨fun ⟨hp,e⟩ => ⟨⟨⟨hp,e.symm ▸ hdiv⟩,e.symm ▸ hd⟩,e⟩,
    fun h => ⟨h.1.1.1,h.2⟩⟩

theorem full (hq : q ∈ slice N) (x : ℝ) :
    ∑ d ∈ q.divisors, block N x d =
      Chebyshev.psi x - x + ∑ p ∈ atMod (capN N) q, proj x N p := by
  have hq0 : q ≠ 0 := Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp hq).1).1
  rw [group hq x _ (Subset.refl _) (Nat.mem_divisors.mpr ⟨one_dvd _,hq0⟩),
    show ((atMod (capN N) q).filter (fun p => p.1 ∈ q.divisors)) = atMod (capN N) q from
      filter_true_of_mem (by intro p hp; exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hp).2,hq0⟩)]

theorem truncated (hq : q ∈ slice N) (hL : 1 ≤ Large80.bound x) :
    ∑ d ∈ (lower N x).filter (fun d => d ∣ q), block N x d = cut N x q := by
  have hq0 : q ≠ 0 := Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp hq).1).1
  have h1 : 1 ∈ (lower N x).filter (fun d => d ∣ q) :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨A76N12.down hq (one_dvd _),by simpa using hL⟩,one_dvd _⟩
  rw [group hq x _ (fun _ hd => Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,hq0⟩) h1]
  unfold cut
  congr 1
  refine sum_congr ?_ fun _ _ => rfl
  ext p
  simp only [mem_filter,lower]
  exact ⟨fun h => ⟨h.1,h.2.1.2⟩,fun h =>
    ⟨h.1,⟨A76N12.down hq (mem_filter.mp h.1).2,h.2⟩,(mem_filter.mp h.1).2⟩⟩

def error (N : ℕ) (x : ℝ) (q : ℕ) :=
  |F20.psiAP x q N - x / q.totient| + BV.psiBad x q

theorem modulus (hq : q ∈ slice N) (x : ℝ) :
    |∑ d ∈ q.divisors, block N x d| ≤ q.totient * error N x q := by
  obtain ⟨hh,ha⟩ := mem_filter.mp hq
  obtain ⟨h1,h2⟩ := mem_Icc.mp hh
  have : NeZero q := ⟨by omega⟩
  have ht : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr h1)
  rw [full hq x,sub_add_eq_add_sub,mul_comm,← div_le_iff₀ ht,
    ← abs_of_pos ht,← abs_div,sub_div]
  unfold error
  rw [add_comm |F20.psiAP x q N - x / q.totient|]
  have hs := A80N05.signed h2 x ha.symm
  rw [abs_sub_comm] at hs
  exact (abs_sub_le _ (F20.psiAP x q N) _).trans (add_le_add hs le_rfl)

theorem inverted (hd : d ∈ lower N x)
    (h : ∀ q ∈ lower N x, error N x q ≤ E) : |block N x d| ≤ d * E := by
  have hd0 : 0 < d := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hd).1).1).1
  have hi := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (f:=block N x)
    (g:=fun q => ∑ j ∈ q.divisors, block N x j)).mp (fun _ _ => rfl) d hd0
  rw [← hi,Nat.sum_divisorsAntidiagonal' (fun a b =>
      (ArithmeticFunction.moebius a:ℝ) * ∑ j ∈ b.divisors, block N x j)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have he : (d:ℝ)*E = ∑ b ∈ d.divisors, (b.totient:ℝ) * E := by
    rw [← sum_mul,← Nat.cast_sum,Nat.sum_totient]
  rw [he]
  refine sum_le_sum fun b hb => ?_
  have hq := down hd (Nat.mem_divisors.mp hb).1
  rw [abs_mul]
  have hu : |(ArithmeticFunction.moebius (d/b):ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=d/b))
  exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans
    ((modulus (mem_filter.mp hq).1 x).trans
      (mul_le_mul_of_nonneg_left (h b hq) (Nat.cast_nonneg _)))

#print axioms inverted
end Article169.Invert80
