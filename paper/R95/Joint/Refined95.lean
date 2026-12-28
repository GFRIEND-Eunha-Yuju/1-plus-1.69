import Angle95

/-! A quantitative dichotomy with four distinct primes in the exceptional
case. The small factor in the second product has exponent at most 0.62775
relative to its companion. The first summand need not be prime. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6500000
open scoped Classical
namespace Article169.Refined95
open Real Finset
open B95N14 (top rate priceAt high)
open Angle95 (upper)
open Pair95 (good)
variable {N m r q : ℕ}

def cut : ℝ := 0.385655045307939
def arg := (top*(1-cut)-(1-top)*cut)/(top*(1-cut)+(1-top)*cut)
theorem price : priceAt cut ≤ 0.871483838869682 := by
  have h := Real.sum_range_sub_log_div_le (x:=arg) (by norm_num [arg,top,cut]) 13
  unfold priceAt
  rw [B95N14.log_ratio (by norm_num [cut]) (by norm_num [cut])]
  norm_num [cut,top,rate,arg,sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).1,(abs_le.mp h).2]

def short (N : ℕ) := (good N).filter fun m ↦ ((N-m:ℕ):ℝ) ≤ Sector.tiny N
def S (N : ℕ) := good N \ (upper N cut ∪ short N ∪ B95N17.bad N)
def exceptions (N : ℕ) := (S N).filter fun m ↦ ¬ m.Prime

theorem data (hn : threshold ≤ N) (hm : m ∈ good N) :
    m < N ∧ Distinct94.balanced (N-m) := by
  have h := Distinct94.shape hn (mem_filter.mp (mem_filter.mp hm).1).1
  exact ⟨h.1,h.2.1⟩

theorem negligible (hn : threshold ≤ N) :
    ((short N).card:ℝ) ≤ H N / 10^150 := by
  have h : (short N).card ≤ (Icc 1 ⌊Sector.tiny N⌋₊).card := by
    apply card_le_card_of_injOn (fun m ↦ N-m)
    · intro m hm
      obtain ⟨hm,hu⟩ := mem_filter.mp hm
      have hl := (data hn hm).1
      exact mem_Icc.mpr ⟨show 1 ≤ N-m by omega,Nat.le_floor hu⟩
    intro m hm n hn' e
    have ha := (data hn (mem_filter.mp hm).1).1
    have hb := (data hn (mem_filter.mp hn').1).1
    change N-m = N-n at e
    omega
  rw [Nat.card_Icc,Nat.add_sub_cancel] at h
  have ht : 0 ≤ Sector.tiny N := by
    unfold Sector.tiny
    have := log_natCast_nonneg N
    positivity
  exact (Nat.cast_le.mpr h).trans ((Nat.floor_le ht).trans (Sector.tiny_bound hn))

theorem count (hn : threshold ≤ N) (he : Even N) :
    0.0003311531660047 * H N < ((S N).card:ℝ) := by
  have h : good N ⊆ S N ∪ (upper N cut ∪ short N ∪ B95N17.bad N) := by
    intro m hm
    by_cases h : m ∈ upper N cut ∪ short N ∪ B95N17.bad N
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨hm,h⟩)
  have hc := Nat.cast_le (α:=ℝ) |>.mpr (((card_le_card h).trans (card_union_le _ _)).trans
    (Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _))
  push_cast at hc
  have hp := P13.hpos (above hn)
  linarith only [hc,hp,Pair95.count_plain hn he,negligible hn,B95N17.bad_tiny hn,
    Angle95.bound (a:=cut) hn he (by norm_num [cut]) (by norm_num [cut,top]),
    mul_le_mul_of_nonneg_right price hp.le]

theorem smaller (hn : threshold ≤ N) (hm : m ∈ S N)
    (hr : r.Prime) (hq : q.Prime) (hle : r ≤ q) (he : N-m = r*q) :
    (r:ℝ) ≤ (q:ℝ)^(0.62775:ℝ) := by
  obtain ⟨hg,h⟩ := mem_sdiff.mp hm
  have hhi : ¬high N cut (N-m) := fun t ↦
    h (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hg,t⟩)))
  have ha : (r:ℝ) ≤ (N:ℝ)^cut := by
    refine le_of_not_gt fun hu ↦ hhi ?_
    intro p hp hd
    rw [he] at hd
    rcases hp.dvd_mul.mp hd with h|h
    · rwa [(Nat.prime_dvd_prime_iff_eq hp hr).mp h]
    rw [(Nat.prime_dvd_prime_iff_eq hp hq).mp h]
    exact hu.trans_le (Nat.cast_le.mpr hle)
  have ht : Sector.tiny N < ((N-m:ℕ):ℝ) := lt_of_not_ge fun t ↦
    h (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hg,t⟩)))
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (above hn))
  have hr' : (0:ℝ) < r := Nat.cast_pos.mpr hr.pos
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr hq.pos
  have hl := log_le_log hr' ha
  rw [log_rpow hN] at hl
  have hpos : 0 < Sector.tiny N := by
    unfold Sector.tiny
    have := log_natCast_nonneg N
    positivity
  have hb := (D89N06.tiny_log_fine hn).trans (log_le_log hpos ht.le)
  rw [he,Nat.cast_mul,log_mul hr'.ne' hq'.ne'] at hb
  rw [← log_le_log_iff hr' (rpow_pos_of_pos hq' _),log_rpow hq']
  unfold cut at hl
  linarith only [hl,hb,log_natCast_nonneg N]

theorem forced (hn : threshold ≤ N) (hm : m ∈ exceptions N) :
    ∃ a b r q : ℕ, B95N17.Four N a b r q ∧ m = a*b ∧ N-m = r*q ∧
      (r:ℝ) ≤ (q:ℝ)^(0.62775:ℝ) := by
  obtain ⟨hm,hp⟩ := mem_filter.mp hm
  obtain ⟨hg,hb⟩ := mem_sdiff.mp hm
  obtain ⟨ha,hk⟩ := mem_filter.mp hg
  obtain ⟨h,hs⟩ := mem_filter.mp ha
  have hc : m ∈ Square94.part N 2 :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨h,hp⟩,hs⟩,Or.resolve_left hk hp⟩
  have ht : ¬ 1 < m.gcd N := fun hd ↦ hb (mem_union_right _ (mem_filter.mpr ⟨hc,hd⟩))
  have hx := Nat.gcd_pos_of_pos_left N (zero_lt_one.trans (Switch95.data (k:=1) hn hc).1)
  have hcop : m.Coprime N := Nat.coprime_iff_gcd_eq_one.mpr (by omega)
  obtain ⟨a,b,r,q,hf,he,hq⟩ := B95N17.shape hn (mem_filter.mpr ⟨hc,hcop⟩)
  exact ⟨a,b,r,q,hf,he,hq,smaller hn hm hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2.2.1.le hq⟩

theorem explicit (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    ∃ T : Finset ℕ, 0.0003311531660047 * GoldbachBelowTwo.H N < (T.card:ℝ) ∧
      ∀ m ∈ T, m < N ∧ ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r ≤ q ∧ N-m = r*q ∧
        (r:ℝ) ≤ (q:ℝ)^(0.62775:ℝ) ∧
        (m.Prime ∨ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ m = a*b ∧
          [a,b,r,q].Nodup ∧ (N:ℝ)^(0.16666666666666666666:ℝ) ≤ (a:ℝ)) := by
  rw [← Nero.e] at hn
  rw [← Nero.h]
  refine ⟨S N,count hn he,?_⟩
  intro m hm
  obtain ⟨ht,r,q,hr,hq,hl,heq,_⟩ := data hn (mem_sdiff.mp hm).1
  refine ⟨ht,?_⟩
  by_cases hp : m.Prime
  · exact ⟨r,q,hr,hq,hl,heq,smaller hn hm hr hq hl heq,.inl hp⟩
  obtain ⟨a,b,x,y,hf,ha,hb,hc⟩ := forced hn (mem_filter.mpr ⟨hm,hp⟩)
  obtain ⟨pa,pb,px,py,hab,hxy,nd,_,hd,_⟩ := hf
  exact ⟨x,y,px,py,hxy.le,hb,hc,.inr ⟨a,b,pa,pb,hab,ha,nd,hd⟩⟩

theorem prime_margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (0.0003277139080047 * H N - (exceptions N).card) < (D b170 N:ℝ) := by
  have h : ((S N).filter Nat.Prime).card + (exceptions N).card = (S N).card :=
    card_filter_add_card_filter_not Nat.Prime
  have hs : (S N).filter Nat.Prime ⊆ A93N10.fitsRows N := by
    intro m hm
    obtain ⟨hm,hp⟩ := mem_filter.mp hm
    obtain ⟨hl,hb⟩ := data hn (mem_sdiff.mp hm).1
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hl,hp⟩,Or.inr hb⟩
  have ht : (S N).card ≤ D b170 N + (exceptions N).card :=
    h ▸ Nat.add_le_add_right (card_le_card hs) _
  have hc := Nat.cast_le (α:=ℝ) |>.mpr ht
  rw [Nat.cast_add] at hc
  linarith only [count hn he,hc]

theorem sufficient (h : ∀ N : ℕ, Even N → threshold ≤ N →
    ((exceptions N).card:ℝ) ≤ 0.0003277139080047 * H N) : Statement312 := by
  intro N he hn
  linarith only [prime_margin hn he,h N he hn]

#print axioms count
#print axioms forced
#print axioms explicit
#print axioms sufficient
end Article169.Refined95
