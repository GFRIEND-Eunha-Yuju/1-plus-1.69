import ArticleInputs
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 125000
noncomputable section
open scoped Classical ComplexConjugate ContDiff UpperHalfPlane MatrixGroups
open MeasureTheory Filter Topology Set
open GoldbachBelowTwo.V7Port.Spectral Review207.Budget.Fold.Journal
open Review207.Budget.Fold.Journal.Book Audit236 Z216.Fold.Print.T17
namespace GoldbachBelowTwo.Hydra051.Independent
open FoldPairs FoldPairs.EKBlock Review208 Review189 Review161
open Z216.Fold.Print (holo)
open Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open GoldbachBelowTwo.Zhu
open GoldbachBelowTwo.Hydra051.Cut59 Shift56 Column51 Single49 Axis53 PairRead60 Gauge62 RealCut68
open FoldPairs.ReadLine FoldPairs.RaySum EKUnique

/-- A single classical system, with the same incoming coset under the two
scalings. No choice of a Fricke eigenbasis or second reference formula. -/
def Common23 : Prop := ∀ (q : ℕ) [NeZero q],
  ∃ (T : Maa) (H : HolData) (_base : (table T H).BasisAt q)
    (m : ℕ) (e : Fin m ≃ Review205.Seeds q) (E : Fin m → Review208.Series) (c d : Coeff m),
    Expansion T 1 ∧ Expansion T (fricke q (NeZero.pos q)) ∧ Petersson (areaAt q) q H ∧
    (∀ i, ContinuesCosets (e i) (E i)) ∧
    (∀ᵐ t : ℝ, ∀ i, (∀ z : ℍ, AnalyticAt ℂ (E i z) (spectral t)) ∧
      ContDiffOn ℝ 1 (↑ₕ (fun z => E i z (spectral t))) UpperHalfPlane.upperHalfPlaneSet ∧
      Fourier t (fun z => E i z (spectral t)) (c t i) ∧
      Fourier t (fun z => E i (fricke q (NeZero.pos q) • z) (spectral t)) (d t i)) ∧
    Discrete27 q T ∧ Continuous26 q c ∧
    ∀ h : ℕ, 0 < h →
      AxisMinus T q h (fun j => FoldPairs.product (printed c h)
        (printed c (Review101.idx true j))) ∧
      AxisPlus T H q h (fun l => FoldPairs.product (printed c h) (printed c l)) ∧
      ∀ (b : Bool) (n : ℕ), 0 < n → ∀ f, test f →
        AxisAcross q T H b h n f (FoldPairs.product (printed c h) (printed d (Review101.idx b n)))


theorem paired_system (s : Common23) : T17Data ∧ F07Data := by
  have both : ∀ (q : ℕ) [NeZero q],
      ∃ (T : Maa) (H : HolData) (base : (table T H).BasisAt q) (m : ℕ)
          (e : Fin m ≃ Review205.Seeds q) (c d : Coeff m),
        Expansion T 1 ∧ Expansion T (fricke q (NeZero.pos q)) ∧ Petersson (areaAt q) q H ∧
        Realized e c ∧
        (∀ᵐ t : ℝ, ∀ i, Fourier t (fun z =>
          Review205.wave critical (e i) t (fricke q (NeZero.pos q) • z)) (d t i)) ∧
        DiscreteBound base.discrete ∧ SignedMoment c ∧
        ∀ h : ℕ, 0 < h →
          AxisMinus T q h (fun j => FoldPairs.product (printed c h)
            (printed c (Review101.idx true j))) ∧
          AxisPlus T H q h (fun l => FoldPairs.product (printed c h) (printed c l)) ∧
          ∀ (b : Bool) (n : ℕ), 0 < n → ∀ f, test f →
            AxisAcross q T H b h n f (FoldPairs.product (printed c h) (printed d (Review101.idx b n))) := by
    intro q hq
    obtain ⟨T,H,base,m,e,E,c,d,ei,ew,pt,he,hx,bd,cm,fm⟩ := s q
    refine ⟨T,H,base,m,e,c,d,ei,ew,pt,?_,?_,discrete27 base.discrete base.pos bd,
      moment26 cm,fm⟩
    · filter_upwards [hx] with t ht i
      obtain ⟨a,b,r,_⟩ := ht i
      have eq : Review205.wave critical (e i) t = fun z => E i z (spectral t) :=
        funext fun z => (he i).at_regular z (a z)
      exact ⟨smoothRow_of_cosets (he i) a b,eq.symm ▸ r⟩
    · filter_upwards [hx] with t ht i
      obtain ⟨a,_,_,r⟩ := ht i
      have eq : Review205.wave critical (e i) t = fun z => E i z (spectral t) :=
        funext fun z => (he i).at_regular z (a z)
      rw [eq]
      exact r
  constructor
  · intro q hq b f hf h n hh hn
    obtain ⟨T,H,base,m,e,c,d,ei,ew,pt,r,w,disc,mom,fm⟩ := both q
    let U : Family m := fun t i => Review205.wave critical (e i) t
    have row : ∀ᵐ t : ℝ, ∀ i, SmoothRow q (U t i) ∧
        Fourier t (U t i) (c t i) ∧
        Fourier t (fun z => U t i (fricke q (NeZero.pos q) • z)) (d t i) := by
      filter_upwards [r,w] with t a b i
      exact ⟨(a i).1,(a i).2,b i⟩
    have ct : ∀ i, ∃ κ : ℂ, IsMaassCuspForm q κ (T.form i) :=
      fun i => ⟨_,base.cusp i⟩
    have hol : ∀ k : Weights false, ∀ i, IsHoloCuspForm q k.val (H.form k.val i) :=
      fun k i => (pt k).cusp i
    have hp : ∀ i, 0 < T.ev i := base.pos
    have dt := base.discrete
    obtain ⟨U',c',d',hi,hw,eu,ec,ed⟩ :=
      maskCharts U c d (fricke q (NeZero.pos q)) (by
        filter_upwards [row] with t r i
        exact ⟨by simpa only [one_smul] using (r i).2.1,(r i).2.2⟩)
    have sm : ∀ᵐ t : ℝ, ∀ i, SmoothRow q (U' t i) := by
      filter_upwards [eu,row] with t e r i
      rw [e]
      exact (r i).1
    obtain ⟨mn,pl,mx⟩ := fm h hh
    refine ⟨T,H,dt,_,foldFamily U',foldCoeff c',foldCoeff d',ei,ew,ct,?_,
      AtChart.fold hi,AtChart.fold hw,square_mask ec mom,?_,?_,?_,?_⟩
    · filter_upwards [smoothRow_fold sm] with _ u _
      exact u
    · exact ⟨hp,disk_bound hp disc false h hh,
        fun j => disk_bound hp disc true (j+1) (Nat.succ_pos j),
        cont_ae (bound_signed mom false h hh) (turn_square ec h),
        fun j => cont_ae (bound_signed mom true (j+1) (Nat.succ_pos j)) (turn_square ec _)⟩
    · exact neg_axis mn (fun j => turn_agree ec ec h _)
    · exact fun _ => ⟨hol,pos_axis pl (fun l _ => turn_agree ec ec h l)⟩
    · exact cross_axis (mx b n hn f hf) (turn_agree ec ed h _)
  · intro q hq h hh
    obtain ⟨T,H,base,m,e,c,d,ei,ew,pt,r,_,bd,sg,fm⟩ := both q
    obtain ⟨mi,pl,_⟩ := fm h hh
    refine ⟨T,H,base,ei,ew,pt,classic_realized r sg,?_,?_,?_⟩
    · intro inst
      exact ⟨base.pos,disk_bound base.pos bd false h hh,
        fun j => disk_bound base.pos bd true (j+1) (Nat.succ_pos j),
        real_cont r sg false hh,fun j => real_cont r sg true (Nat.succ_pos j)⟩
    · exact neg_axis mi (fun j => real_pair r (Int.natCast_ne_zero.mpr hh.ne')
        (Z216.Fold.Print.T17.idx_ne true (Nat.succ_pos j)))
    · exact pos_axis pl (fun l hl => real_pair r (Int.natCast_ne_zero.mpr hh.ne')
        (Int.natCast_ne_zero.mpr hl.ne'))

theorem trace_common (s : Common23) : TwoRoot75.Trace :=
  let a := paired_system s
  Independent.trace a.1 a.2

#print axioms paired_system
#print axioms trace_common
end GoldbachBelowTwo.Hydra051.Independent
