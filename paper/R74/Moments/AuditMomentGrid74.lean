import MomentRange74

set_option autoImplicit false
open Filter
open Article169 Article169.Sift

example : ∀ᶠ N : ℕ in atTop, Even N →
    Joint.Pooled N 1.7094362074748683 ∧ Budget64.rowFee N ≤ 1.7094362074748683 :=
  MomentActual74.eventual

example (h : ∀ᶠ N : ℕ in atTop, Even N →
    (∑ p ∈ V20.survivors N, ((Duo55.hits (V20.low N (N-p))).choose 3 : ℝ)) ≤
      0.292138592096755777 * H N) :
    ∀ᶠ N : ℕ in atTop, Even N → Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 :=
  MomentActual74.eventual_of_all h

example (d : MomentPrice74.Shift) (h : MomentPrice74.Fits (219681 * 55) d) :
    0 ≤ MomentGrid74.cost144 d := MomentGrid74.optimal144 d h

example (d : MomentPrice74.Shift) (p : ℕ) (h : MomentPrice74.Fits p d) :
    63.57654753533298471843 - MomentGrid74.cost144 d + 0.16988773441762 < R - 18 * 1.699998 :=
  MomentGrid74.limit d p h

example {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 0.001812725960232)
    (d : MomentPrice74.Shift) (h : MomentPrice74.Fits (219681 * 55) d) :
    0 ≤ MomentRange74.price q d := MomentRange74.optimal hq hu d h

example {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 0.001812725960232)
    (d : MomentPrice74.Shift) (p : ℕ) (h : MomentPrice74.Fits p d) :
    MomentRange74.leading q - MomentRange74.price q d + 0.14916 < R - 18 * 1.699998 :=
  MomentRange74.barrier hq hu d p h

#print axioms Article169.MomentPrice74.baseline
#print axioms Article169.MomentPrice74.optimal
#print axioms Article169.MomentPrice74.unpenalized

#print axioms Article169.MomentGrid74.optimal144
#print axioms Article169.MomentGrid74.unpenalized144
#print axioms Article169.MomentGrid74.limit

#print axioms Article169.MomentActual74.raw
#print axioms Article169.MomentActual74.certificate_iff
#print axioms Article169.MomentActual74.of_charge
#print axioms Article169.MomentActual74.of_total_charge
#print axioms Article169.MomentActual74.of_all
#print axioms Article169.MomentActual74.eventual_of_all
#print axioms Article169.MomentActual74.marked_lower
#print axioms Article169.MomentActual74.eventual

#print axioms Article169.MomentRange74.optimal
#print axioms Article169.MomentRange74.any_fee
#print axioms Article169.MomentRange74.envelope
#print axioms Article169.MomentRange74.barrier
#print axioms Article169.MomentRange74.envelope_gap
