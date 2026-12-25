import OrbitRead59
/-! The signed integer cusp problem, using the same lifts as `OrbitData`.
    The tested entry is (P T_j M⁻¹)₂₁, not an auxiliary CRT predicate. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3600000
noncomputable section
open Review189
namespace GoldbachBelowTwo.Hydra051.Projective59
open OrbitRead59 BottomRow59
variable {q : ℕ} {A B D E : ℤ}

def Hit (B D : ℤ) (i : IndexB q) : Prop :=
  ∃ j : ℤ, (q:ℤ) ∣ B * lower i - (B*j+D)*i.1.val

lemma prod (w : Divs q) : (w.val:ℤ) * ↑(q/w.val) = q := by
  exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors w.property)

lemma lift_det (i : IndexB q) : ∃ u v : ℤ,
    u*lower i-i.1.val*v=1 ∧ (u:ZMod (modB i.1)) = i.2.toMul.val :=
  (lift_exists i).choose_spec

lemma hit_iff (hP : A*D-B*E=1) (i : IndexB q) : Hit B D i ↔
    ∃ c : ℤ, B = i.1.val*c ∧ IsCoprime c (↑(q/i.1.val):ℤ) ∧
      i.2.toMul.val = ((c*A:ℤ) : ZMod (modB i.1)) := by
  obtain ⟨u,v,hm,hu⟩ := lift_det i
  let w : ℤ := i.1.val
  let R : ℤ := ↑(q/i.1.val)
  have hw : w ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.pos_of_mem_divisors i.1.property).ne'
  have hq : w*R=q := prod i.1
  have key (c : ℤ) (hb : B = w*c) : Hit B D i ↔ ∃ X Y, Row w R c A (lower i) X Y := by
    constructor
    · rintro ⟨j,hj⟩
      refine ⟨B*j+D,-(A*j+E),by rw [← hb];linear_combination hP,?_⟩
      apply (mul_dvd_mul_iff_left hw).mp
      rw [hq,show w*(B*j+D-lower i*c) = -(B*lower i-(B*j+D)*w) by rw [hb];ring]
      exact dvd_neg.mpr hj
    · rintro ⟨X,Y,hd,hl⟩
      let j := -(E*X+D*Y)
      have hx : B*j+D=X := by
        unfold j
        rw [← hb] at hd
        linear_combination X*hP - D*hd
      refine ⟨j,?_⟩
      change (q:ℤ) ∣ B*lower i - (B*j+D)*w
      rw [hx, hb, ← hq, show w*c*lower i-X*w = -(w*(X-lower i*c)) by ring]
      exact dvd_neg.mpr (mul_dvd_mul_left w hl)
  have conv (c : ℤ) : i.2.toMul.val = ((c*A:ℤ) : ZMod (modB i.1)) ↔
      (Int.gcd w R:ℤ) ∣ c*A-u := by
    rw [← hu,ZMod.intCast_eq_intCast_iff_dvd_sub]
    simp only [w,R,Int.gcd_natCast_natCast,modB]
  constructor
  · intro hit
    have hbw : w ∣ B := by
      obtain ⟨j,hj⟩ := hit
      have h1 : w ∣ B*lower i := by
        have h2 := dvd_trans (show w ∣ (q:ℤ) from ⟨R,hq.symm⟩) hj
        exact (dvd_sub_left (dvd_mul_left w (B*j+D))).mp h2
      have hc : IsCoprime (lower i) w := ⟨u,-v,by change u*lower i + -v*(i.1.val:ℤ) = 1;linear_combination hm⟩
      exact hc.symm.dvd_of_dvd_mul_right h1
    obtain ⟨c,hb⟩ := hbw
    obtain ⟨_,hc,he⟩ := (admissible_iff hm).mp ((key c hb).mp hit)
    exact ⟨c,hb,hc,(conv c).mpr he⟩
  · rintro ⟨c,hb,hc,he⟩
    refine (key c hb).mpr ((admissible_iff hm).mpr ⟨?_,hc,(conv c).mp he⟩)
    exact ⟨D,-E,by rw [← hb];linear_combination hP⟩

lemma divisor_eq (hP : A*D-B*E=1) (i : IndexB q) (h : Hit B D i) :
    i.1.val = Int.gcd B q := by
  obtain ⟨c,hb,⟨x,y,hc⟩,_⟩ := (hit_iff hP i).mp h
  apply Int.ofNat_inj.mp
  refine Int.gcd_greatest (by positivity) ⟨c,hb⟩ ⟨_,(prod i.1).symm⟩ ?_
  intro e he he'
  have h' : e ∣ x*B+y*q := dvd_add (dvd_mul_of_dvd_right he _) (dvd_mul_of_dvd_right he' _)
  rwa [show x*B+y*q=(i.1.val:ℤ) by linear_combination x*hb - y*prod i.1 + (i.1.val:ℤ)*hc] at h'

lemma unit_cast {z : ℤ} {g : ℕ} (h : IsCoprime z (g:ℤ)) : IsUnit (z : ZMod g) := by
  obtain ⟨x,y,he⟩ := h
  apply isUnit_of_dvd_one
  refine ⟨x,?_⟩
  have h' := congrArg (fun a : ℤ => (a:ZMod g)) he
  push_cast at h'
  simpa [mul_comm,eq_comm] using h'

/-- Every unimodular first column has one and only one genuine label,
    including a zero or negative bottom entry and the case q=1. -/
theorem unique_label [NeZero q] (hP : A*D-B*E=1) : ∃! i : IndexB q, Hit B D i := by
  let a : Divs q := ⟨Int.gcd B q, Nat.mem_divisors.mpr
    ⟨Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right B q), NeZero.ne q⟩⟩
  have ha : (a.val:ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.pos_of_mem_divisors a.property).ne'
  obtain ⟨c,hb⟩ := Int.gcd_dvd_left B q
  change B = (a.val:ℤ)*c at hb
  have hc : IsCoprime c (↑(q/a.val):ℤ) := by
    refine ⟨Int.gcdA B q,Int.gcdB B q,mul_left_cancel₀ ha ?_⟩
    have hd : (a.val:ℤ) = B * Int.gcdA B q + (q:ℤ) * Int.gcdB B q := Int.gcd_eq_gcd_ab B q
    linear_combination -hd - (Int.gcdA B q)*hb + (Int.gcdB B q)*prod a
  have hu : IsCoprime A (a.val:ℤ) := ⟨D,-(c*E),by rw [hb] at hP;linear_combination hP⟩
  obtain ⟨u,he⟩ := unit_cast (g:=modB a) ((hc.of_isCoprime_of_dvd_right
    (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right a.val (q/a.val)))).mul_left
    (hu.of_isCoprime_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left a.val (q/a.val)))))
  refine ⟨⟨a,Additive.ofMul u⟩,(hit_iff hP _).mpr ⟨c,hb,hc,he⟩,?_⟩
  rintro ⟨b,v⟩ h
  have hab : b = a := Subtype.ext (divisor_eq hP _ h)
  subst b
  obtain ⟨d,hd,_,hv⟩ := (hit_iff hP _).mp h
  have hdc : d=c := mul_left_cancel₀ ha (hd.symm.trans hb)
  subst d
  have hvu : v = Additive.ofMul u := Additive.toMul.injective (Units.ext (hv.trans he.symm))
  rw [hvu]

#print axioms hit_iff
#print axioms unique_label
end GoldbachBelowTwo.Hydra051.Projective59
