import Published7
import C19Right
import C19K
import C20Bridge
import evidence73.Lock73

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 150000
open Lean Lean.Elab.Command DirichletCharacter
namespace GoldbachBelowTwo.Hydra051.LockSeven

def grh : Prop := RiemannHypothesis ∧
  ∀ (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n), χ.IsPrimitive → χ ≠ 1 →
    ∀ z : ℂ, LFunction χ z = 0 → gammaFactor χ z ≠ 0 → z.re = 1 / 2

def minimum : Prop := ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
  ∃ p : ℕ, Nat.Prime p ∧ p < N ∧ (Nat.Prime (N-p) ∨
    ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r ≤ q ∧ N-p = r*q ∧
      (r:ℝ) ≤ (q:ℝ)^((349999:ℝ)/500000))

example : b170 = (349999 : ℝ) / 500000 := rfl
example : ((1.69719243072854:ℝ)-1) = 69719243072854 / 100000000000000 := by norm_num

def enhanced : Prop := ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu ((1.69719243072854:ℝ)-1) N
open Independent Independent.Article4 Z216.Fold.Print.T17 GoldbachBelowTwo.V7Port.Spectral Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book Audit236
run_cmd liftTermElabM do
  let env ← getEnv
  for (root,goal) in #[(``R7.Published.target,``minimum),
       (``R7.Published.target_strict,``StrictPair.pairs),(``R7.Published.target_1697,``enhanced)] do
    let .thmInfo th ← getConstInfo root | throwError "theorem missing"
    let mut v := th.type
    let mut body := th.value
    let mut cnt := 0
    for (n,ref) in #[(`u,``Topa24),(`v,``R6.Page.One),(`s,``R7.Published.Sieve),
        (`r,``R6.Sources.Point),(`m,``R6.Sources.Maass),(`h,``R6.Sources.Hol),
        (`g,``R7.GRH),(`k,``R7.Published.P26)] do
      let .forallE k x b bi := v | throwError "missing input {n}"
      unless k == n && bi == BinderInfo.default && !x.hasLooseBVars do
        throwError "binder {k}, expected {n}"
      let .defnInfo d ← getConstInfo ref | throwError "expected definition {ref}"
      unless ← Meta.isDefEq x d.value do throwError "changed input {n}"
      let .lam _ _ rest _ := body.consumeMData | throwError "missing lambda {n}"
      unless rest.hasLooseBVar 0 do throwError "unused parameter {n}"
      IO.println s!"BINDER {root} {n} defeq {ref} USED"
      body := rest
      v := b
      cnt := cnt + 1
    let .defnInfo spec ← getConstInfo goal | throwError "no goal"
    unless !v.hasLooseBVars && spec.value.isAppOf ``Exists do throwError "bad endpoint"
    unless ← Meta.isDefEq v spec.value do throwError "endpoint changed"
    IO.println s!"PASS {root} binders={cnt} goal={goal}"
  let edges := #[
    (``R7.Published.trace,``R7.journal_concrete),
    (``R7.Published.trace,``R7.Published.unpack),
    (``R7.Published.trace,``R7.Published.specialize),
    (``R7.Published.target,``R7.journal_b170),
    (``R7.Published.target,``R7.Published.unpack),
    (``R7.Published.target,``R7.Published.specialize),
    (``R7.Published.target_strict,``R7.journal_strict),
    (``R7.Published.target_strict,``R7.Published.unpack),
    (``R7.Published.target_strict,``R7.Published.specialize),
    (``R7.Published.target_1697,``R7.journal_1697),
    (``R7.Published.target_1697,``R7.Published.unpack),
    (``R7.Published.target_1697,``R7.Published.specialize),
    (``R7.Published.target_real,``R7.journal_real),
    (``R7.Published.target_real,``R7.Published.unpack),
    (``R7.Published.target_real,``R7.Published.specialize),
    (``R7.Published.unpack,``R7.Published.pullback),
    (``R7.Published.pullback,``R7.Published.shiftMaass),
    (``R7.journal_b170,``R7.peer_b170),
    (``R7.journal_b170,``R7.journal_value),
    (``R7.journal_b170,``R7.classical_large),
    (``R7.journal_b170,``R7.single_of_point),
    (``R7.journal_b170,``R7.lower_of_maass),
    (``R7.journal_b170,``R7.upper_of_hol),
    (``R7.journal_b170,``R7.d14_grh_iff),
    (``R7.journal_strict,``R7.peer_strict),
    (``R7.journal_strict,``R7.journal_value),
    (``R7.journal_strict,``R7.classical_large),
    (``R7.journal_strict,``R7.single_of_point),
    (``R7.journal_strict,``R7.lower_of_maass),
    (``R7.journal_strict,``R7.upper_of_hol),
    (``R7.journal_strict,``R7.d14_grh_iff),
    (``R7.journal_real,``R7.journal_strict),
    (``R7.journal_real,``R7.d14_power),
    (``R7.journal_1697,``R7.journal_strict),
    (``R7.journal_1697,``R7.d14_pairs_iff),
    (``R7.journal_concrete,``R7.selected),
    (``R7.journal_concrete,``R7.classical_large),
    (``R7.journal_concrete,``R7.d14_grh_iff),
    (``R7.journal_concrete,``R7.gap),
    (``R7.journal_concrete,``R6.Page.one_to_source),
    (``R7.journal_concrete,``R6.Sources.to_mixed),
    (``R7.fixed_mixed,``R7.fixed),
    (``R7.fixed_mixed,``R7.D17.guards),
    (``R7.fixed_mixed,``R7.D17.absoluteM),
    (``R7.fixed_mixed,``R7.journal_value),
    (``R7.journal_value,``R7.D19.one_value),
    (``R7.journal_value,``R7.selected),
    (``R7.journal_value,``R7.gap),
    (``R7.journal_value,``R7.classical_large),
    (``R7.D19.one_value,``R7.D19.transfer),
    (``R7.D19.one_value,``R7.D19.mt),
    (``R7.D19.one_value,``R7.D19.ht),
    (``R7.D19.mt,``R7.D19.summable_wm),
    (``R7.peer_b170,``R6.Page.one_b170),
    (``R7.peer_b170,``R7.one),
    (``R7.peer_b170,``R7.large_di),
    (``R7.peer_b170,``R7.get_point),
    (``R7.peer_b170,``R7.get_maass),
    (``R7.peer_b170,``R7.get_hol),
    (``R7.peer_b170,``R7.get_gap),
    (``R7.peer_strict,``R6.Page.one_strict),
    (``R7.peer_strict,``R7.one),
    (``R7.peer_strict,``R7.large_di),
    (``R7.peer_strict,``R7.get_point),
    (``R7.peer_strict,``R7.get_maass),
    (``R7.peer_strict,``R7.get_hol),
    (``R7.peer_strict,``R7.get_gap),
    (``R7.get_point,``R7.fixed),
    (``R7.get_maass,``R7.fixed),
    (``R7.get_hol,``R7.fixed),
    (``R7.get_gap,``R7.D06.from_first),
    (``R7.gap,``R7.get_gap),
    (``R7.gap,``R7.fixed),
    (``R7.one,``R7.fixed),
    (``R7.levels,``R7.list_at),
    (``R7.levels,``R7.at_level),
    (``R7.at_level,``R7.ListData.realize),
    (``R7.at_level,``R6.holomorphic),
    (``R7.at_level,``Article5.hasIncident),
    (``R7.ListData.realize,``R7.simultaneous),
    (``R7.ListData.realize,``R7.ListData.series),
    (``R7.ListData.series,``R7.series_of_total),
    (``R7.simultaneous,``R7.column),
    (``R7.column,``R7.move),
    (``R7.move,``R7.shear_of_height),
    (``R7.span_of_total,``R7.finite_reconstruction),
    (``R7.series_of_total,``R7.span_of_total),
    (``R7.series_of_total,``R6.cross_area),
    (``R7.classical_large,``R7.Catalogue.data),
    (``R7.Catalogue.finite,``R7.D11.escape),
    (``R7.total_of_orthogonal,``R7.TestCusp.norm_zero),
    (``R7.TestCusp.norm_zero,``R7.move),
    (``R7.TestCusp.norm_zero,``R7.TestCusp.primitive),
    (``R7.large_di,``R7.ListData.series),
    (``R7.large_di,``R7.ListData.esc),
    (``R7.lower_of_maass,``R7.selected),
    (``R7.lower_of_maass,``R6.Sources.to_maass),
    (``R6.Page.one_b170,``R6.Sources.route_b170),
    (``R6.Page.one_strict,``R6.Sources.route_strict),
    (``R6.Page.one_b170,``R6.Page.assemble),
    (``R6.Page.one_strict,``R6.Page.assemble),
    (``R6.Page.assemble,``R6.Page.one_to_source),
    (``R6.Page.assemble,``B6.exceptional17_of_gap),
    (``R6.Page.assemble,``R6.Sources.gap_from_rows),
    (``R6.Page.one_to_source,``Article5.systems),
    (``R6.Page.one_to_source,``R6.Page.unit),
    (``R6.Page.one_to_source,``R6.Page.wave_integrable),
    (``R6.Page.one_to_source,``R6.Page.swap),
    (``R6.Page.one_to_source,``R6.Page.hlimit),
    (``R6.Page.one_to_source,``R6.Page.mlimit),
    (``R6.Page.one_to_source,``Geometry17.finite_side),
    (``R6.Page.one_to_source,``B10.rawW),
    (``R6.Page.one_to_all,``R6.Page.one_to_source),
    (``R6.Page.one_to_all,``R6.Page.of_concrete),
    (``R6.Page.all_to_one,``R6.Page.nonempty_of_maass),
    (``R6.Page.all_to_one,``Article5.hasIncident),
    (``R6.Page.all_to_one,``R6.holomorphic),
    (``R6.Page.one_iff,``R6.Page.one_to_all),
    (``R6.Page.one_iff,``R6.Page.all_to_one),
    (``R6.Page.one_iff,``R6.Page.equality_iff),

    (``R6.Page.literal_b170,``R6.Sources.route_b170),
    (``R6.Page.literal_strict,``R6.Sources.route_strict),
    (``R6.Page.literal_b170,``R6.Page.bridge),
    (``R6.Page.literal_strict,``R6.Page.bridge),
    (``R6.Page.bridge,``R6.Page.to_T17),
    (``R6.Page.bridge,``B6.exceptional17_of_gap),
    (``R6.Page.bridge,``R6.Sources.gap_from_rows),
    (``R6.Page.to_T17,``R6.Page.nonempty_of_maass),
    (``R6.Page.to_T17,``R6.holomorphic),
    (``R6.Page.to_T17,``Article5.hasIncident),
    (``R6.Page.to_T17,``Article5.systems),
    (``R6.Page.to_T17,``R6.Page.unit),
    (``R6.Page.to_T17,``R6.Page.wave_integrable),
    (``R6.Page.to_T17,``R6.Page.swap),
    (``R6.Page.to_T17,``R6.Page.hlimit),
    (``R6.Page.to_T17,``R6.Page.mlimit),
    (``R6.Page.to_T17,``Geometry17.finite_side),
    (``R6.Page.to_T17,``B10.rawW),
    (``R6.Page.unit,``R6.C19.incident_geometric),
    (``R6.Page.wave_integrable,``Article5.Incident.matching),
    (``R6.Page.wave_integrable,``mixed_integrable),
    (``R6.Page.mlimit,``TwoRoot75.sums),
    (``R6.Page.mlimit,``Ordered23.maassPrefix_limit),
    (``R6.Page.hlimit,``B7.limit_printed),
    (``R6.Page.of_concrete,``Article5.value_of_paper),
    (``R6.Page.equality_iff,``R6.Page.of_concrete),
    (``R6.Page.equality_iff,``R6.Page.to_T17),

    (``R6.Sources.route_b170,``R6.Sources.from_articles),
    (``R6.Sources.route_b170,``R6.Sources.to_point),
    (``R6.Sources.route_b170,``R6.Sources.to_maass),
    (``R6.Sources.route_b170,``R6.Sources.to_hol),
    (``R6.Sources.route_b170,``R6.Sources.gap_from_rows),
    (``R6.Sources.route_strict,``R6.Sources.from_articles_strict),
    (``R6.Sources.route_strict,``R6.Sources.to_point),
    (``R6.Sources.route_strict,``R6.Sources.to_maass),
    (``R6.Sources.route_strict,``R6.Sources.to_hol),
    (``R6.Sources.route_strict,``R6.Sources.gap_from_rows),
    (``R6.Sources.gap_from_rows,``B6.gap_of_exceptional17),
    (``R6.Sources.gap_from_rows,``B6.signed_root),
    (``R6.Sources.gap_from_rows,``B6.ks_sqrt_iff),
    (``R6.Sources.gap_from_rows,``R6.Bare.base),
    (``R6.Sources.gap_from_rows,``R6.C20.exists_petersson),
    (``R6.Bare.base,``R6.basis_of_hilbert),
    (``R6.Bare.base,``R6.Bare.forHol),
    (``R6.Sources.to_hol,``B5.exact215),
    (``R6.Sources.to_hol,``B5.series704),
    (``R6.Sources.to_hol,``B5.invariant),
    (``R6.Sources.to_hol,``R6.C20.exists_petersson),
    (``R6.Sources.to_point,``B3.printed27_of_rows),
    (``R6.Sources.to_point,``R6.Bare.base),
    (``R6.Sources.to_point,``R6.Bare.exp),
    (``R6.Sources.to_maass,``R6.Bare.sample),
    (``R6.Sources.to_maass,``R6.Bare.base),
    (``R6.Bare.sample,``B4.unique704),
    (``R6.Bare.sample,``B4.radial_scale),
    (``R6.Sources.from_articles,``Article5.journal_b170),
    (``R6.Sources.from_articles,``R6.mixed_to_kuznetsov),
    (``R6.Sources.from_articles,``R6.Sources.to_mixed),
    (``R6.Sources.from_articles,``R6.Sources.to_sieve),
    (``R6.Sources.from_articles,``P39.all_bases),
    (``R6.Sources.from_articles,``B2.selected_of_printed),
    (``R6.Sources.from_articles_strict,``Article5.journal_strict),
    (``R6.Sources.from_articles_strict,``R6.Sources.to_mixed),
    (``R6.Sources.from_articles_strict,``R6.Sources.to_sieve),
    (``R6.Sources.to_sieve,``R6.C18.printed_of_DI230),
    (``R6.Sources.to_sieve,``R6.Sources.to_DI230),
    (``R6.Sources.to_DI230,``R6.SeriesRows.rows),
    (``R6.Sources.to_mixed,``R6.Bare.extend),
    (``R6.Sources.to_mixed,``B7.canonical_IW),
    (``R6.Sources.to_mixed,``B2.hol_of_area),
    (``R6.SeriesRows.rows,``R6.FourierRow.classical),
    (``R6.FourierRow.classical,``R6.fourier_decay),
    (``R6.FourierRow.classical,``R6.C15.translated_frame),
    (``R6.FourierRow.classical,``R6.C15.diag_unscale),
    (``R6.fourier_decay,``R6.cusp_decay),
    (``R6.fourier_decay,``B9.sym_of_fourier),
    (``R6.cusp_decay,``R6.cusp_estimate),
    (``R6.cusp_estimate,``R6.high_spec),
    (``R6.high_spec,``R6.high_real),
    (``R6.high_spec,``R6.high_osc),
    (``R6.bare_witnesses,``R6.holomorphic),
    (``R6.bare_witnesses,``Article5.hasIncident),
    (``R6.bare_witnesses,``Article5.systems),
    (``R6.holomorphic,``R6.C20.exists_petersson),
    (``R6.holomorphic,``B7.canonical_IW),
    (``R6.basis_of_hilbert,``R6.cross_area),
    (``R6.basis_of_hilbert,``R6.finite_energy),
    (``R6.cross_area,``R6.transfer),
    (``R6.cross_area,``R6.orthogonal),
    (``R6.orthogonal,``R6.dual_zero),
    (``R6.orthogonal,``R6.limit_prod),
    (``Article5.journal_b170,``Article5.single_b170),
    (``Article5.journal_strict,``Article5.single_strict),
    (``Article5.journal_b170,``Article5.energy_of_paper),
    (``Article5.journal_b170,``Article5.trace_of_paper),
    (``Article5.journal_b170,``Article5.sieve_of_paper),
    (``Article5.journal_b170,``Article5.point_of_paper),
    (``Article5.journal_b170,``Article5.maass_of_paper),
    (``Article5.journal_b170,``Article5.hol_of_paper),
    (``Article5.journal_b170,``Article5.floor_of_ks),
    (``Article5.journal_b170,``B6.laplacian_iff_gap),
    (``Article5.energy_of_paper,``B1.samples_of_topa),
    (``Article5.trace_of_paper,``Article5.Incident.axis_eq),
    (``Article5.Incident.axis_eq,``Article5.Incident.matching),
    (``Article5.Incident.matching,``B20.trace_reindex),
    (``Article5.Incident.matching,``incoming_unique),
    (``Article5.Incident.matching,``spatial_constructed),
    (``B20.trace_reindex,``B20.incoming_at_chart),
    (``Article5.sieve_of_paper,``P39.chart_data),
    (``Article5.point_of_paper,``B13.identify),
    (``Article5.point_of_paper,``B5.invariant),
    (``Article5.maass_of_paper,``B4.finite_of_printed),
    (``Article5.maass_of_paper,``B4.rotate),
    (``Article5.hol_of_paper,``B5.tail_iff),
    (``Article5.hol_of_paper,``B5.invariant),
    (``Article5.single_b170,``scalar_b170),
    (``Article5.single_strict,``scalar_strict),
    (``Article5.single_b170,``Article5.scalar),
    (``Article5.single_strict,``Article5.scalar),
    (``Article5.single_b170,``B13.ens215_of_dyadic),
    (``Article5.single_b170,``HolShort.upper),
    (``Article5.single_b170,``Article5.upper),
    (``Article5.single_b170,``Article5.lower),
    (``Article5.single_b170,``Article5.gap),
    (``Article5.single_b170,``Article5.sieve),
    (``Article5.single_b170,``Article5.point),
    (``Article5.single_b170,``B1.energy_topa),
    (``B1.energy_topa,``B1.energy_samples),
    (``B1.energy_topa,``B1.topa_of_samples),
    (``B1.energy_samples,``B1.k_energy),
    (``Article5.sieve,``B2.selected_of_printed),
    (``Article5.sieve,``Article5.printed),
    (``Article5.printed,``Article5.hasFrame),
    (``Article5.printed,``Article5.hasFrames),
    (``Article5.printed,``P39.di15_of_frames),
    (``Article5.printed,``P39.slashExpansion),
    (``Article5.printed,``B12.basis_iff_area),
    (``Article5.point,``B3.printed27_of_rows),
    (``Article5.point,``Article5.rows),
    (``Article5.rows,``Article5.hasFrame),
    (``Article5.lower,``Article5.hasFrame),
    (``Article5.gap,``Article5.hasFrame),
    (``Article5.gap,``B6.signed_root),
    (``B13.ens215_of_dyadic,``B13.finite_of_dyadic),
    (``B13.finite_of_dyadic,``B13.on_window),
    (``HolShort.upper,``HolShort.reduce),
    (``HolShort.reduce,``HolShort.qmoment_fixed),
    (``Article5.scalar,``B14.exists_dyadic),
    (``Article5.scalar,``B14.piece_window),
    (``Article5.scalar,``Article5.on_piece),
    (``Article5.scalar,``Article5.add),
    (``Article5.on_piece,``B17.test_induction_on),
    (``Article5.on_piece,``Article5.read_at),
    (``Article5.on_piece,``Article5.add),
    (``Article5.on_piece,``Article5.smul),
    (``Article5.on_piece,``delta_eq),
    (``Article5.add,``B18.deltaSide_add),
    (``Article5.add,``FullTest.main_linear),
    (``Article5.add,``B15.transform_add),
    (``Article5.add,``B15.holo_add),
    (``Article5.add,``B16.transform_true_add),
    (``Article5.smul,``B18.deltaSide_smul),
    (``Article5.smul,``FullTest.main_linear),
    (``Article5.smul,``B15.transform_smul),
    (``Article5.smul,``B15.holo_smul),
    (``Article5.smul,``B16.transform_true_smul),
    (``FullTest.main_linear,``FullTest.trunc_linear),
    (``FullTest.trunc_linear,``FullTest.fill),
    (``Article5.read_at,``B10.rawW),
    (``Article5.read_at,``Article5.Spectra.maass_eq),
    (``Article5.read_at,``Article5.Spectra.hol_eq),
    (``Article5.read_at,``Article5.Waves.axis_eq),
    (``Article5.read_at,``main_eq),
    (``Article5.Spectra.hol_eq,``B7.tsum_eq),
    (``Article5.Spectra.maass_eq,``FullTest.parameter_eq),
    (``Article5.Waves.axis_eq,``B8.wave_mix),
    (``Article5.Waves.axis_eq,``FullTest.ae_value),
    (``Article5.Waves.axis_eq,``actual_cont),
    (``B8.wave_mix,``B8.fourier_unique),
    (``B8.wave_mix,``B8.combined_expansions),
    (``B8.wave_mix,``spatial_constructed),
    (``B8.wave_mix,``B8.spatial_mix),
    (``delta_eq,``Geometry17.printed_side),
    (``actual_cont,``unique_mix),
    (``main_eq,``cutoff_eq),
    (``cutoff_eq,``maass_cut),
    (``cutoff_eq,``hol_block),
    (``maass_cut,``Audit236.mixed_cap),
    (``hol_block,``Fricke64.hshift),
    (``hol_block,``Audit236.Petersson.block),
    (``scalar_b170,``reconstructed_b170),
    (``scalar_b170,``joint_of_scalar),
    (``scalar_b170,``P39.all_bases),
    (``scalar_strict,``reconstructed_strict),
    (``scalar_strict,``joint_of_scalar),
    (``scalar_strict,``P39.all_bases),
    (``joint_of_scalar,``converge),
    (``joint_of_scalar,``Geometry17.finite_side),
    (``converge,``P39.frames_of_selected),
    (``converge,``mixed_integrable),
    (``converge,``TwoRoot75.sums),
    (``converge,``truncation4_limit),
    (``P39.frames_of_selected,``P39.di_of_selected),
    (``P39.frames_of_selected,``P39.sym_of_mseries),
    (``P39.frames_of_selected,``P39.undo_shift),
    (``P39.di_of_selected,``P39.chart_basis),
    (``P39.di_of_selected,``P39.expansion_of_mem_space),
    (``reconstructed_b170,``Cut59.mixed23_b170),
    (``reconstructed_b170,``reconstructed_inputs),
    (``reconstructed_inputs,``P39.di15_of_frames),
    (``reconstructed_inputs,``six_inputs),
    (``six_inputs,``concrete_of_joint),
    (``six_inputs,``estimate24),
    (``six_inputs,``Transfer38.lemma38_of_printed27),
    (``six_inputs,``P39.toLemma39),
    (``six_inputs,``MichelA13.michelRaw72),
    (``six_inputs,``BHM14.raw72_of_bhm),
    (``six_inputs,``parameterBound_of_topa15),
    (``estimate24,``T24Projection.expected_of_printed),
    (``concrete_of_joint,``mixed_integrable),
    (``concrete_of_joint,``TwoRoot75.sums),
    (``concrete_of_joint,``truncation4_limit),
    (``Cut59.mixed23_strict,``Cut59.exact_mixed23),
    (``Cut59.mixed23_strict,``StrictPair.descend),
    (``Cut59.mixed23_b170,``Cut59.exact_mixed23),
    (``Cut59.mixed23_b170,``Cut59.weaken_prints),
    (``Cut59.exact_mixed23,``Cut59.exact_article73),
    (``Cut59.exact_mixed23,``Independent.printed_formula),
    (``Cut59.exact_mixed23,``Independent.printed_gap),
    (``Cut59.exact_mixed23,``Projection.sieve),
    (``Cut59.exact_mixed23,``Projection.point),
    (``Independent.printed_formula,``Independent.mixed_of_print),
    (``Independent.printed_formula,``Independent.mixed23_formula),
    (``Independent.mixed_of_print,``SeriesBridge.integrate),
    (``Independent.mixed23_formula,``Independent.incoming_density),
    (``Independent.mixed23_formula,``FoldTrace75.project),
    (``Independent.mixed23_formula,``Reverse64.side),
    (``Independent.incoming_density,``Independent.read_incoming),
    (``Independent.incoming_density,``Independent.source_germ),
    (``Independent.read_incoming,``Independent.readChart),
    (``Independent.read_incoming,``Regular60.read),
    (``Independent.printed_gap,``Independent.real_gap_of_books),
    (``Independent.real_gap_of_books,``Independent.gap_one),
    (``Independent.gap_one,``Independent.in_book),
    (``Projection.sieve,``Projection.form),
    (``Projection.point,``Projection.correct),
    (``Projection.form,``Projection.correct),
    (``Projection.correct,``Audit236.MSeries.project),
    (``Independent.readChart,``FoldPairs.ReadLine.read_T)]
  for (p,c) in edges do
    let .thmInfo th ← getConstInfo p | throwError "missing theorem {p}"
    unless th.value.getUsedConstants.contains c do throwError "missing edge {p} → {c}"
  IO.println s!"PASS {edges.size} direct proof edges"
  IO.println s!"IMPORTED {env.header.moduleNames.size}"
#print R6.Page.One
#print axioms R6.Page.one_b170
#print axioms R6.Page.one_strict
#print axioms R6.Page.one_to_all
#print axioms R6.Page.one_iff
#check @R6.Page.one_b170
#check @R6.Page.one_strict
#check @R6.Page.one_iff
#print R6.Page.Equality
#print R6.Page.Hsum
#print R6.Page.continuous
#print R6.Page.wave
#print R6.Page.UnitIncoming
#print R6.Sources.wt
#print kloostermanSide
#print FullTest.kernel151
#print axioms R6.Page.literal_b170
#print axioms R6.Page.literal_strict
#print axioms R6.Page.equality_iff
#check @R6.Page.literal_b170
#check @R6.Page.literal_strict
#check @R6.Page.equality_iff
#print axioms R6.Sources.route_b170
#print axioms R6.Sources.route_strict
#check @R6.Sources.route_b170
#check @R6.Sources.route_strict
#print R6.Sources.Point
#print R6.Sources.Maass
#print R6.Sources.Hol
#print R6.Sources.Gap
#print R6.Bare
#print Audit235.Printed2
#print Audit235.Printed3
#print axioms R6.Sources.from_articles
#print axioms R6.Sources.from_articles_strict
#print axioms R6.C19.incident_geometric
#print axioms R6.C19.K_unique
#print axioms R6.C20.goalH
#print axioms R6.bare_witnesses
#check @R6.Sources.from_articles
#print R6.Sources.T17
#print R6.Sources.DI
#print R6.FourierRow
#print R6.SeriesRows
#print axioms Article5.journal_b170
#print axioms Article5.journal_strict
#check @Article5.journal_b170
#print Topa24
#print Article5.Kuznetsov23
#print Article5.Incident
#print Article5.Spectra
#print P39.Pascadi39
#print Transfer38.Printed27
#print B4.Printed215
#print Upper215
#print GoldbachBelowTwo.Audit217.StandardGRH
#print B6.LaplacianKS
end GoldbachBelowTwo.Hydra051.LockSeven
