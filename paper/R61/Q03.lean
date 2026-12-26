import R61.Base61

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
open scoped Classical

namespace Article169.BQ03

open Finset Base60 Base61 Anchor57 Base59 Sift Tables V20
variable {N p q r : ℕ}

private def marks (N : ℕ) := (J12a.band N 0).powersetCard 2 ×ˢ BQ12.strip N
private def pack (x : Finset ℕ × ℕ) : Finset ℕ := insert x.2 x.1

private theorem band_prime {i q : ℕ} (hq : q ∈ J12a.band N i) : q.Prime :=
  (F18.mem_late.mp (mem_filter.mp (mem_filter.mp hq).1).1).1

private theorem strip_prime (hq : q ∈ BQ12.strip N) : q.Prime :=
  (F18.mem_late.mp (mem_filter.mp (mem_filter.mp hq).1).1).1

private theorem outside (hr : r ∈ BQ12.strip N) {u : Finset ℕ}
    (hu : u ⊆ J12a.band N 0) : r ∉ u := by
  intro hru
  have hrl := (mem_filter.mp hr).2.1
  have hru0 := (mem_filter.mp (hu hru)).2
  omega

private theorem pack_inj (N : ℕ) : Set.InjOn pack (↑(marks N) : Set (Finset ℕ × ℕ)) := by
  rintro ⟨s,r⟩ hs ⟨t,q⟩ ht h
  obtain ⟨hs0,hr⟩ := mem_product.mp (show (s,r) ∈ marks N from hs)
  obtain ⟨ht0,hq⟩ := mem_product.mp (show (t,q) ∈ marks N from ht)
  change insert r s = insert q t at h
  have hrq : r = q := by
    have hm : r ∈ insert q t := h ▸ mem_insert_self r s
    exact (mem_insert.mp hm).resolve_right (outside hr (mem_powersetCard.mp ht0).1)
  subst q
  have he := congrArg (fun u : Finset ℕ => u.erase r) h
  simp only [erase_insert (outside hr (mem_powersetCard.mp hs0).1),
    erase_insert (outside hr (mem_powersetCard.mp ht0).1)] at he
  exact Prod.ext he rfl

private theorem pack_prime {x : Finset ℕ × ℕ} (hx : x ∈ marks N) :
    ∀ q ∈ pack x, q.Prime := by
  obtain ⟨hs,hr⟩ := mem_product.mp hx
  intro q hq
  rcases mem_insert.mp hq with rfl | hq
  · exact strip_prime hr
  · exact band_prime ((mem_powersetCard.mp hs).1 hq)

/-- The exact actual-prime transposition for two first-band marks and one strip mark. -/
theorem triple_actual (N : ℕ) :
    triple N =
      ∑ t ∈ family N, V04.restricted N ordinary (fun _ => 1) (modulus t) := by
  have hfamily : family N = (marks N).image pack := rfl
  rw [hfamily, sum_image (pack_inj N), triple]
  simp only [← Prime55.count_eq, S14.count, ← sum_boole]
  rw [sum_comm (s := marks N)]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨ha,hc⟩ := mem_filter.mp hp
  rw [show a N p = (Anchor57.start N p).card by rfl,
    show c N p = ((BQ12.strip N).filter (fun q => q ∣ N-p)).card by rfl,
    ← card_powersetCard]
  rw [sum_boole]
  norm_cast
  rw [← card_product]
  congr 1
  ext z
  rcases z with ⟨t,r⟩
  simp only [marks, mem_product, mem_powersetCard, mem_filter]
  constructor
  · rintro ⟨⟨ht,hcard⟩,⟨hr,hd⟩⟩
    have hsub : t ⊆ J12a.band N 0 := ht.trans (filter_subset _ _)
    refine ⟨⟨⟨hsub,hcard⟩,hr⟩,?_⟩
    exact (Q10.forall_dvd_iff_prod_dvd (pack (t,r)) (N-p)
      (pack_prime (show (t,r) ∈ marks N from mem_product.mpr ⟨mem_powersetCard.mpr ⟨hsub,hcard⟩,hr⟩))).mp
      (fun q hq => by
        rcases mem_insert.mp hq with rfl | hq
        · exact hd
        · exact (mem_filter.mp (ht hq)).2)
  · rintro ⟨⟨⟨ht,hcard⟩,hr⟩,hd⟩
    have hpdiv := (Q10.forall_dvd_iff_prod_dvd (pack (t,r)) (N-p)
      (pack_prime (show (t,r) ∈ marks N from mem_product.mpr ⟨mem_powersetCard.mpr ⟨ht,hcard⟩,hr⟩))).mpr hd
    have hstart : t ⊆ Anchor57.start N p := by
      intro q hq
      exact mem_filter.mpr ⟨ht hq, hpdiv q (mem_insert_of_mem hq)⟩
    exact ⟨⟨hstart,hcard⟩,⟨hr, hpdiv r (mem_insert_self _ _) ⟩⟩



private def pairMarks (N : ℕ) := J12a.band N 0 ×ˢ BQ12.strip N
private def pairPack (x : ℕ × ℕ) : Finset ℕ := insert x.2 {x.1}
private def pairFamily (N : ℕ) := (pairMarks N).image pairPack

private theorem pair_ne {q r : ℕ} (hq : q ∈ J12a.band N 0)
    (hr : r ∈ BQ12.strip N) : q ≠ r := by
  intro h
  subst r
  have hq0 := (mem_filter.mp hq).2
  have hq3 := (mem_filter.mp hr).2.1
  omega

private theorem pair_pack_inj (N : ℕ) :
    Set.InjOn pairPack (↑(pairMarks N) : Set (ℕ × ℕ)) := by
  rintro ⟨q,r⟩ hqr ⟨s,t⟩ hst h
  obtain ⟨hq,hr⟩ := mem_product.mp (show (q,r) ∈ pairMarks N from hqr)
  obtain ⟨hs,ht⟩ := mem_product.mp (show (s,t) ∈ pairMarks N from hst)
  change insert r {q} = insert t {s} at h
  have hrt : r = t := by
    have hm : r ∈ insert t {s} := h ▸ mem_insert_self r {q}
    rcases mem_insert.mp hm with hrt | hrs
    · exact hrt
    · exact (pair_ne hs hr (mem_singleton.mp hrs).symm).elim
  subst t
  have he := congrArg (fun u : Finset ℕ => u.erase r) h
  have hrq : r ≠ q := (pair_ne hq hr).symm
  have hrs : r ≠ s := (pair_ne hs hr).symm
  have hrq : r ∉ ({q} : Finset ℕ) := by simpa using (pair_ne hq hr).symm
  have hrs : r ∉ ({s} : Finset ℕ) := by simpa using (pair_ne hs hr).symm
  simp only [erase_insert hrq, erase_insert hrs] at he
  have hqs : q = s := by simpa using he
  subst s
  rfl

private theorem pair_prime {q r : ℕ} (hq : q ∈ J12a.band N 0)
    (hr : r ∈ BQ12.strip N) : ∀ x ∈ pairPack (q,r), x.Prime := by
  intro x hx
  rcases mem_insert.mp hx with rfl | hx
  · exact strip_prime hr
  · have hxeq : x = q := mem_singleton.mp hx
    subst x
    exact band_prime hq
private theorem modulus_pos {s : Finset ℕ} (hs : ∀ q ∈ s, q.Prime) :
    0 < modulus s :=
  Finset.prod_pos fun q hq => (hs q hq).pos

/-- The actual-prime transposition for one first-band mark and one strip mark. -/
theorem cross_actual (N : ℕ) :
    cross N =
      ∑ t ∈ pairFamily N, V04.restricted N ordinary (fun _ => 1) (modulus t) := by
  have hfamily : pairFamily N = (pairMarks N).image pairPack := rfl
  rw [hfamily, sum_image (pair_pack_inj N), cross]
  simp only [← Prime55.count_eq, S14.count, ← sum_boole]
  rw [sum_comm (s := pairMarks N)]
  refine sum_congr rfl fun p hp => ?_
  rw [show a N p = (Anchor57.start N p).card by rfl,
    show c N p = ((BQ12.strip N).filter (fun q => q ∣ N-p)).card by rfl]
  rw [sum_boole]
  norm_cast
  rw [← card_product]
  congr 1
  ext z
  rcases z with ⟨q,r⟩
  simp only [mem_product, mem_filter]
  simp only [pairMarks, Anchor57.start, mem_product, mem_filter]
  constructor
  · rintro ⟨⟨hq,hdq⟩,⟨hr,hdr⟩⟩
    refine ⟨⟨hq,hr⟩,?_⟩
    exact (Q10.forall_dvd_iff_prod_dvd (pairPack (q,r)) (N-p)
      (pair_prime hq hr)).mp (fun x hx => by
        rcases mem_insert.mp hx with rfl | hx
        · exact hdr
        · have hxeq : x = q := mem_singleton.mp hx
          subst x
          exact hdq)
  · rintro ⟨⟨hq,hr⟩,hd⟩
    have hpdiv := (Q10.forall_dvd_iff_prod_dvd (pairPack (q,r)) (N-p)
      (pair_prime hq hr)).mpr hd
    exact ⟨⟨hq,hpdiv q (mem_insert_of_mem (mem_singleton_self _))⟩,
      ⟨hr,hpdiv r (mem_insert_self _ _)⟩⟩

/-- A uniform interval upper for the actual-prime cross count. -/
theorem cross_actual_upper (N : ℕ) :
    cross N ≤
      ∑ t ∈ pairFamily N, ap N (fun _ => 1) (modulus t) := by
  rw [cross_actual]
  exact sum_le_sum fun t _ => (V04.restricted_bounds (N := N) (fun _ => 1)
    (fun _ _ => zero_le_one) ordinary (modulus t)).2

/-- The corresponding actual-prime upper for two first-band marks and one strip mark. -/
theorem triple_actual_upper (N : ℕ) :
    triple N ≤
      ∑ t ∈ family N, ap N (fun _ => 1) (modulus t) := by
  rw [triple_actual]
  exact sum_le_sum fun t _ => (V04.restricted_bounds (N := N) (fun _ => 1)
    (fun _ _ => zero_le_one) ordinary (modulus t)).2
end Article169.BQ03

