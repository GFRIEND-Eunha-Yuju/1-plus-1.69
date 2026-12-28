import A96N18
import Risk96

/-! A narrow right-hand prime product. The alternative on the left is
explicit: it can be prime or the product of two distinct primes. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 7000000
open scoped Classical
namespace Article169.Narrow96
open Real Finset A96N18
open A86N05 (primitive)
open B95N17 (left Four)
variable {N m r q : ℕ} {t b : ℝ}

open A95N11 (rate)
open Square94 (part rest repeated)
open Distinct94 (outputs accepted)

theorem collected96 (hn : threshold ≤ N) (he : Even N) (t : ℝ) :
    rate * (CN N / log N * (box N t).card) + refund N t <
      ((fleet N t).card:ℝ) + 6.07456157100827118399380434691 * H N := by
  have hl := Nat.cast_le (α:=ℝ) |>.mpr (ledger N t)
  have hc := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card
    (show part N 2 ⊆ rest N from filter_subset _ _))
  change (↑((many N).card + (part N 2).card):ℝ) = _ at hc
  push_cast at hl hc
  unfold refund
  linarith only [hl,hc,signed_space hn he t,Risk96.high hn he,Risk96.premium_nn hn,Refined95.negligible hn,
    B95N17.bad_tiny hn,Square94.tiny hn,Distinct94.tail hn,A92N20.four_small hn,P13.hpos (above hn)]

def cut : ℝ := 0.374296082
def vol : ℝ := 1.0956077749787797

theorem area : vol + 1/10^28 ≤ primitive cut - primitive (1/6) := by
  have h := Real.sum_range_le_log_div (x:=((5*cut)-2*(1-cut))/(5*cut+2*(1-cut)))
    (by norm_num [cut]) (by norm_num [cut]) 15
  have h₂ := Real.sum_range_le_log_div (x:=(1:ℝ)/3) (by norm_num) (by norm_num) 20
  have heq : primitive cut - primitive (1/6) = log 2 + log (5*cut/(2*(1-cut))) := by
    unfold primitive
    rw [← log_div (by norm_num [cut] : cut ≠ 0) (by norm_num [cut]),
      ← log_div (by norm_num : (1:ℝ)/6 ≠ 0) (by norm_num),
      ← log_div (by norm_num [cut]) (by norm_num),← log_mul (by norm_num) (by norm_num [cut])]
    norm_num [cut]
  rw [heq]
  norm_num [vol,cut,sum_range_succ] at h h₂ ⊢
  linarith only [h,h₂]

theorem convert_bound (hn : threshold ≤ N) (hr : r.Prime) (hq : q.Prime)
    (h : (r:ℝ) ≤ (N:ℝ)^t) (ht : Sector.tiny N < (r:ℝ)*q)
    (hb : 0 ≤ b) (hc : (1+b)*t ≤ b*(1-1/10^236)) :
    (r:ℝ) ≤ (q:ℝ)^b := by
  obtain ⟨hl,hu⟩ := logs hn hr hq h ht
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr hr.pos
  have hq' := Nat.cast_pos (α:=ℝ) |>.mpr hq.pos
  rw [← log_le_log_iff hp (rpow_pos_of_pos hq' _),log_rpow hq']
  linarith only [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 1+b),
    mul_le_mul_of_nonneg_left hu hb,mul_le_mul_of_nonneg_right hc (log_natCast_nonneg N)]

theorem shape (hn : threshold ≤ N) (ht : t ≤ 0.41175)
    (hb : 0 ≤ b) (hc : (1+b)*t ≤ b*(1-1/10^236)) (hm : m ∈ fleet N t) :
    m < N ∧ ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r < q ∧ N-m = r*q ∧ (r:ℝ) ≤ (q:ℝ)^b ∧
      (m.Prime ∨ ∃ a c : ℕ, a.Prime ∧ c.Prime ∧ a < c ∧ m = a*c ∧
        [a,c,r,q].Nodup ∧ (N:ℝ)^(0.16666666666666666666:ℝ) ≤ (a:ℝ)) := by
  refine ⟨(Refined95.data hn (mem_inter.mp (mem_sdiff.mp hm).1).1).1,?_⟩
  by_cases hp : m.Prime
  · obtain ⟨r,q,hr,hq,he,e,hs,hu⟩ := witness hn hm
    exact ⟨r,q,hr,hq,he,e,convert_bound hn hr hq hs hu hb hc,Or.inl hp⟩
  have hi : m ∈ (fleet N t).filter fun x => ¬x.Prime := mem_filter.mpr ⟨hm,hp⟩
  rw [← bijection hn ht] at hi
  obtain ⟨⟨⟨a,c⟩,r,q⟩,hx,rfl⟩ := mem_image.mp hi
  obtain ⟨hx,hs,hu⟩ := mem_filter.mp hx
  have hf : Four N a c r q := (mem_filter.mp hx).2
  obtain ⟨pa,pc,pr,pq,hac,hrq,nd,e,hd,_⟩ := hf
  refine ⟨r,q,pr,pq,hrq,?_,convert_bound hn pr pq hs hu hb hc,
    Or.inr ⟨a,c,pa,pc,hac,rfl,nd,hd⟩⟩
  change N-a*c = r*q
  omega


theorem narrow (hn : threshold ≤ N) (he : Even N) {w : ℝ} (ha : 1/6 ≤ t) (hb : t ≤ 0.41175)
    (hw : w + 1/10^28 ≤ primitive t - primitive (1/6)) (hu : w ≤ 2) :
    (rate*w - 6.07456157100827118399380434691) * H N + refund N t <
      ((fleet N t).card:ℝ) := by
  have h := mul_lt_mul_of_pos_left (scale hn ha hb hw hu) (by norm_num [rate] : 0 < rate)
  linarith only [h,collected96 hn he t]

theorem count (hn : threshold ≤ N) (he : Even N) :
    0.000777950800497 * H N + refund N cut < ((fleet N cut).card:ℝ) := by
  have h := narrow hn he (by norm_num [cut]) (by norm_num [cut]) area (by norm_num [vol])
  unfold A95N11.rate vol at h
  linarith only [h,P13.hpos (above hn)]

theorem explicit (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    ∃ T : Finset ℕ, 0.000777950800497 * GoldbachBelowTwo.H N < (T.card:ℝ) ∧
      ∀ m ∈ T, m < N ∧ ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r < q ∧ N-m = r*q ∧
        (r:ℝ) ≤ (q:ℝ)^(0.5982:ℝ) ∧
        (m.Prime ∨ ∃ a c : ℕ, a.Prime ∧ c.Prime ∧ a < c ∧ m = a*c ∧
          [a,c,r,q].Nodup ∧ (N:ℝ)^(0.16666666666666666666:ℝ) ≤ (a:ℝ)) := by
  rw [← Nero.e] at hn
  rw [← Nero.h]
  refine ⟨fleet N cut,?_,fun _ hm => shape hn (by norm_num [cut]) (by norm_num)
    (by norm_num [cut]) hm⟩
  linarith only [count hn he,refund_nn hn he cut]

def paperCut : ℝ := 0.37426337136491382909351
def paperVol : ℝ := 1.09546810198359556621059

theorem paperArea : paperVol + 1/10^28 ≤ primitive paperCut - primitive (1/6) := by
  have h := Real.sum_range_le_log_div (x:=((5*paperCut)-2*(1-paperCut))/(5*paperCut+2*(1-paperCut)))
    (by norm_num [paperCut]) (by norm_num [paperCut]) 21
  have h₂ := Real.sum_range_le_log_div (x:=(1:ℝ)/3) (by norm_num) (by norm_num) 29
  have heq : primitive paperCut - primitive (1/6) = log 2 + log (5*paperCut/(2*(1-paperCut))) := by
    unfold primitive
    rw [← log_div (by norm_num [paperCut] : paperCut ≠ 0) (by norm_num [paperCut]),
      ← log_div (by norm_num : (1:ℝ)/6 ≠ 0) (by norm_num),
      ← log_div (by norm_num [paperCut]) (by norm_num),← log_mul (by norm_num) (by norm_num [paperCut])]
    norm_num [paperCut]
  rw [heq]
  norm_num [paperVol,paperCut,sum_range_succ] at h h₂ ⊢
  linarith only [h,h₂]

theorem paperCount (hn : threshold ≤ N) (he : Even N) :
    0.0000034392580000022698 * H N + refund N paperCut < ((fleet N paperCut).card:ℝ) := by
  have h := narrow hn he (by norm_num [paperCut]) (by norm_num [paperCut]) paperArea (by norm_num [paperVol])
  unfold A95N11.rate paperVol at h
  linarith only [h,P13.hpos (above hn)]

theorem paper (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    ∃ T : Finset ℕ, 0.0000034392580000022698 * GoldbachBelowTwo.H N < (T.card:ℝ) ∧
      ∀ m ∈ T, m < N ∧ ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r < q ∧ N-m = r*q ∧
        (r:ℝ) ≤ (q:ℝ)^(0.598116450656390763:ℝ) ∧
        (m.Prime ∨ ∃ a c : ℕ, a.Prime ∧ c.Prime ∧ a < c ∧ m = a*c ∧
          [a,c,r,q].Nodup ∧ (N:ℝ)^(0.16666666666666666666:ℝ) ≤ (a:ℝ)) := by
  rw [← Nero.e] at hn
  rw [← Nero.h]
  refine ⟨fleet N paperCut,?_,fun _ hm => shape hn (by norm_num [paperCut]) (by norm_num)
    (by norm_num [paperCut]) hm⟩
  linarith only [paperCount hn he,refund_nn hn he paperCut]

def smallCut : ℝ := 0.37426322611423270973902
def smallVol : ℝ := 1.09546748175853795021994

theorem smallArea : smallVol + 1/10^28 ≤ primitive smallCut - primitive (1/6) := by
  have h := Real.sum_range_le_log_div (x:=((5*smallCut)-2*(1-smallCut))/(5*smallCut+2*(1-smallCut)))
    (by norm_num [smallCut]) (by norm_num [smallCut]) 21
  have h₂ := Real.sum_range_le_log_div (x:=(1:ℝ)/3) (by norm_num) (by norm_num) 29
  have heq : primitive smallCut - primitive (1/6) = log 2 + log (5*smallCut/(2*(1-smallCut))) := by
    unfold primitive
    rw [← log_div (by norm_num [smallCut] : smallCut ≠ 0) (by norm_num [smallCut]),
      ← log_div (by norm_num : (1:ℝ)/6 ≠ 0) (by norm_num),
      ← log_div (by norm_num [smallCut]) (by norm_num),← log_mul (by norm_num) (by norm_num [smallCut])]
    norm_num [smallCut]
  rw [heq]
  norm_num [smallVol,smallCut,sum_range_succ] at h h₂ ⊢
  linarith only [h,h₂]

theorem smallCount (hn : threshold ≤ N) (he : Even N) :
    9.0414e-18 * H N + refund N smallCut < ((fleet N smallCut).card:ℝ) := by
  have h := narrow hn he (by norm_num [smallCut]) (by norm_num [smallCut]) smallArea (by norm_num [smallVol])
  unfold A95N11.rate smallVol at h
  linarith only [h,P13.hpos (above hn)]

theorem small (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    ∃ T : Finset ℕ, 9.0414e-18 * GoldbachBelowTwo.H N < (T.card:ℝ) ∧
      ∀ m ∈ T, m < N ∧ ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r < q ∧ N-m = r*q ∧
        (r:ℝ) ≤ (q:ℝ)^(0.598116079689695735:ℝ) ∧
        (m.Prime ∨ ∃ a c : ℕ, a.Prime ∧ c.Prime ∧ a < c ∧ m = a*c ∧
          [a,c,r,q].Nodup ∧ (N:ℝ)^(0.16666666666666666666:ℝ) ≤ (a:ℝ)) := by
  rw [← Nero.e] at hn
  rw [← Nero.h]
  refine ⟨fleet N smallCut,?_,fun _ hm => shape hn (by norm_num [smallCut]) (by norm_num)
    (by norm_num [smallCut]) hm⟩
  linarith only [smallCount hn he,refund_nn hn he smallCut]

#print axioms explicit
#print axioms paper
#print axioms small
end Article169.Narrow96
