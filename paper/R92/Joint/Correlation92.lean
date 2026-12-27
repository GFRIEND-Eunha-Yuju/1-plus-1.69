import B90N02
import Reverse92
import A92N01

/-! Both sieves count the same underlying prime remainders. The orientation
factor is charged before comparing a phase sum with the truncated score. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.Correlation92
open Finset Real
open A92N01 (outputs missed)
open Reverse92 (score supported)
open A90N18 (marksAt M core wing Y)
open A90N09.Coupled (pairWave)
open A90N09 (edge)
open B90N09 (primeMass mass)
open Clip90 (saved)
variable {N p : ℕ}

theorem support (hn : threshold ≤ N) :
    supported N (outputs N \ Exceptions.removed N) := by
  intro p hp
  obtain ⟨hp,ho⟩ := mem_sdiff.mp hp
  obtain ⟨⟨a,b⟩,hx,rfl⟩ := mem_image.mp hp
  obtain ⟨hx,hp⟩ := mem_filter.mp hx
  obtain ⟨hx,hu⟩ := mem_filter.mp hx
  obtain ⟨ha,hb⟩ := mem_product.mp hx
  obtain ⟨_,hpa,hxa⟩ := mem_filter.mp ha
  obtain ⟨_,hpb,hxb⟩ := mem_filter.mp hb
  change a*b ≤ N at hu
  change Nat.Prime (N-a*b) at hp
  change N-a*b ∉ Exceptions.removed N at ho
  have hv : 1 < a*b := hpa.one_lt.trans_le (Nat.le_mul_of_pos_right _ hpb.pos)
  have hmem : N-a*b ∈ primes N := mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩
  have hd : ¬ N-a*b ∣ N := fun h ↦
    ho (mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp,h,(zero_lt_one.trans (above hn)).ne'⟩))
  have hN := zero_lt_one.trans (show (1:ℝ) < N by exact_mod_cast (above hn))
  have hl := log_pos (show (1:ℝ) < N by exact_mod_cast (above hn))
  have hmin (r : ℕ) (hr : r ∈ (a*b).primeFactors) : Y ≤ V04.size N r := by
    obtain ⟨hp',hd',_⟩ := Nat.mem_primeFactors.mp hr
    have hc : (N:ℝ)^edge < r := by
      rcases hp'.dvd_mul.mp hd' with h|h
      · rw [(Nat.prime_dvd_prime_iff_eq hp' hpa).mp h]
        exact hxa
      · rw [(Nat.prime_dvd_prime_iff_eq hp' hpb).mp h]
        exact hxb
    have ht := log_lt_log (rpow_pos_of_pos hN _) hc
    rw [log_rpow hN] at ht
    exact (show Y ≤ edge by norm_num [Y,edge]).trans ((le_div_iff₀ hl).mpr ht.le)
  have he : N-(N-a*b) = a*b := Nat.sub_sub_self hu
  have hh : Tables.rough N (N-(N-a*b)) := by
    rw [he]
    exact ⟨hv,fun r hr ↦ le_trans (by norm_num [Y] : (100:ℝ)/1149 ≤ Y) (hmin r hr)⟩
  change N-a*b ∈ Base57.clean N ∧ Two (N-(N-a*b)) ∧ marksAt N (N-a*b) Y = 0
  refine ⟨mem_inter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hmem,he.symm ▸ hv,hd⟩,hh⟩,
    mem_sdiff.mpr ⟨hmem,ho⟩⟩,Or.inr ?_,?_⟩
  · rcases le_total a b with h|h
    · exact ⟨a,b,hpa,hpb,h,he⟩
    · exact ⟨b,a,hpb,hpa,h,he.trans (Nat.mul_comm a b)⟩
  · unfold marksAt
    rw [he]
    apply card_eq_zero.mpr
    refine eq_empty_iff_forall_notMem.mpr fun r hr ↦ ?_
    exact (hmin r (mem_filter.mp hr).1).not_gt (mem_filter.mp hr).2

theorem outputs_le (hn : threshold ≤ N) :
    2 * ((outputs N).card:ℝ) ≤ score N + 2 * H N / 10^107 := by
  have hc : ((outputs N).card:ℝ) ≤ ((outputs N \ Exceptions.removed N).card:ℝ) +
      (Exceptions.removed N).card := by
    have he := card_sdiff_add_card_inter (outputs N) (Exceptions.removed N)
    exact_mod_cast (he.symm.le.trans (Nat.add_le_add_left (card_le_card inter_subset_right) _))
  unfold score
  linarith only [hc,Reverse92.aggregate (support hn),Clip90.split N Y,
    Exceptions.removed_card hn]

theorem sixth_identity (hn : threshold ≤ N) :
    pairWave N 6 + mass N = 6 * primeMass N := by
  have h := B90N09.identity hn (k:=6) (by decide)
  unfold B90N09.clean at h
  rw [B90N09.spill_six hn le_rfl] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h]

def difference (N : ℕ) := 6 * score N - (pairWave N 6 + mass N)

theorem interval (hn : threshold ≤ N) :
    -(12 * H N / 10^107) ≤ difference N ∧
    difference N ≤ 12 * (D b170 N:ℝ) + (30/10^100 + 12/10^107) * H N := by
  unfold difference
  rw [sixth_identity hn]
  constructor
  · linarith only [A92N01.prime_upper N,outputs_le hn]
  · have hu : 2 * (B b170 N:ℝ) ≤ primeMass N + 5 * (H N / 10^100) :=
      B90N03.prime_floor hn
    linarith only [(Reverse92.band hn).2,hu]

theorem sufficient (hn : threshold ≤ N)
    (h : (0.000041271096 + 30/10^100 + 12/10^107) * H N < difference N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  linarith only [h,(interval hn).2]

theorem matched (hn : threshold ≤ N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    |difference N| ≤ (0.000041271096 + 30/10^100 + 12/10^107) * H N := by
  rw [abs_le]
  obtain ⟨hl,hu⟩ := interval hn
  constructor <;> linarith only [hl,hu,hd,P13.hpos (above hn)]

/-- The goal also follows from the signed linear sieve and the moving cut,
without any hypothesis on a phase sum. -/
theorem signed (hn : threshold ≤ N) (he : Even N) :
    (1.014141592608 - 9.581e-12 - 1/10^107) * H N + A90N07.credit N +
      B90N02.floor N ≤ (D b170 N:ℝ) + score N / 2 + C89N08.mainRate * H N := by
  linarith only [B90N15.balance hn he,B90N02.loss_bound hn he,(Reverse92.band hn).1]

#print axioms support
#print axioms outputs_le
#print axioms sixth_identity
#print axioms interval
#print axioms sufficient
#print axioms matched
#print axioms signed
end Article169.Correlation92

