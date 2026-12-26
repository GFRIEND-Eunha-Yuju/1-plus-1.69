import Route58.Pool58
import Route58.N09
import Route58.N10
import Route58.N13
import Route58.N14
import Route58.N18
import Route58.N15

/-! Count the enlarged support of the logarithmically weighted first band.
The omitted mass of complements with three or four prime factors is retained. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4800000
open scoped Classical
namespace Article169.Boost58
open Finset Filter Base58
variable {N p : ℕ}

def both (N : ℕ) := Base57.candidates N ∪ hot N

theorem first (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.175859165138 * H N < Anchor57.mass N := by
  rw [BM01.mass hn]
  linarith only [BN10.band0_lower hn he hb,BN15.explicit_error hn he,
    Band55.small_error hn hb,P13.hpos (above hn)]

theorem first_residual (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.175859165137 * H N < 0.265 * (D b170 N:ℝ) + Anchor57.charge N 3 + Anchor57.charge N 4 := by
  have hu := BM09.balance hn (fun _ hp => BM14.upper hn hp)
    (fun _ hp => BM02.late hn hp) (fun _ hp => BM05.fits hn hp)
  linarith only [first hn he hb,hu,P13.hpos (above hn)]

theorem boost (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.196888170668 * H N < bonus N := by
  linarith only [first hn he hb,BN10.gain_sharp hn he hb,P13.hpos (above hn)]

theorem many (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.6957179175 * H N < ((hot N).card:ℝ) := by
  linarith only [boost hn he hb,BN09.mass_sharp hn,P13.hpos (above hn)]

theorem union_lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    2.2039959345 * H N < ((both N).card:ℝ) := by
  rw [both,card_union_of_disjoint (BN18.separate N),Nat.cast_add]
  linarith only [Richert57.many hn he hb,many hn he hb]

theorem properties (hn : threshold ≤ N) (hp : p ∈ hot N) :
    p.Prime ∧ p < N ∧ Squarefree (N-p) ∧
    2 ≤ (N-p).primeFactorsList.length ∧ (N-p).primeFactorsList.length ≤ 4 ∧
    (∀ q ∈ (N-p).primeFactors, 100/1149 ≤ V04.size N q) ∧
    (∃ r ∈ (N-p).primeFactors, V04.size N r < 0.105) ∧
    ((N-p).primeFactorsList.length = 2 → Fits b170 (N-p)) := by
  obtain ⟨ha,hb,hc,hd,hg⟩ := BN18.properties hn hp
  have hv := (mem_inter.mp (mem_filter.mp hp).1).1
  exact ⟨ha,hb,hc,hd,BN13.late hn hp,(mem_filter.mp hv).2.2,hg,fun h => BN13.fit hn hp (by omega)⟩

theorem removed_rank (hn : threshold ≤ N) (hp : p ∈ removed N) :
    (N-p).primeFactorsList.length = 3 ∨ (N-p).primeFactorsList.length = 4 := by
  obtain ⟨hh,hl⟩ := mem_filter.mp hp
  have hu := BN13.late hn hh
  omega

theorem residual (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.196888170667 * H N < 0.283 * (D b170 N:ℝ) + bill N := by
  linarith only [boost hn he hb,BN09.balance_sharp hn,P13.hpos (above hn)]

theorem count (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : bill N ≤ 0.19688719735 * H N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  linarith only [residual hn he hb,h,P13.hpos (above hn)]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    0.6957179175 * H N < ((hot N).card:ℝ) ∧
    2.2039959345 * H N < ((both N).card:ℝ) ∧
    0.196888170667 * H N < 0.283 * (D b170 N:ℝ) + bill N ∧
    (∀ p ∈ removed N, (N-p).primeFactorsList.length = 3 ∨ (N-p).primeFactorsList.length = 4) := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  exact ⟨many hn he hb,union_lower hn he hb,residual hn he hb,fun _ => removed_rank hn⟩

def sufficient (N : ℕ) : Prop := bill N ≤ 0.19688719735 * H N ∨
  Sharp54.bill N - 5.3207547 * Third58.refund N ≤ 49.95241383696 * H N ∨
  Anchor57.charge N 3 + Anchor57.charge N 4 ≤ 0.17585825373 * H N

theorem combine (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : sufficient N) : (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  rcases h with h | h | h
  · exact count hn he hb h
  · exact Pool58.count hn he hb h
  · linarith only [first_residual hn he hb,h,P13.hpos (above hn)]

theorem eventual_count : ∀ᶠ N : ℕ in atTop, Even N → sufficient N →
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  exact combine hn he hb

theorem article (h : ∀ N, Even N → threshold ≤ N →
    Prefix54.Uniform N ∧ sufficient N) : Statement312 := by
  intro N he hn
  exact combine hn he (h N he hn).1 (h N he hn).2

end Article169.Boost58
