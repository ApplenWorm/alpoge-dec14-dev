import P.M10377

noncomputable section

namespace w439130.w705092.v651840

open w772194 (w566298 w316825 w095509 w823998)

namespace w678505

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open w772194 (v506607 w142498)

theorem w086785 {m : ℕ} : Continuous fun z : v506607 m => w142498 z := by
  unfold w142498
  exact continuous_finsetSum _ fun i _ => ((continuous_apply i).norm).pow 2

theorem w182259 {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y] {m : ℕ}
    (C : w310941 Y m) (hp : Continuous C.p) : Continuous C.α := by
  show Continuous fun x => Real.log (1 + w142498 (C.p x))
  refine Continuous.log (continuous_const.add (w086785.comp hp)) fun x => ?_
  have : 0 ≤ w142498 (C.p x) := Finset.sum_nonneg fun i _ => by positivity
  linarith

theorem w253431 {m : ℕ} (a : v506607 (m + 1)) (B N Ω : Set (v506607 (m + 1)))
    (hK : IsCompact (closure B)) (w881652 : closure B ⊆ Ω) (hN : IsOpen N)
    (w579418 : ∀ z ∈ Ω, w282760 a z = 0 → z ∈ N) (hcont : Continuous (w282760 a)) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ B ∩ {z | ‖w282760 a z‖ < ε} ⊆ N := by
  have hK' : IsCompact (closure B \ N) := hK.diff hN
  rcases (closure B \ N).eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, le_rfl, fun z hz => ?_⟩
    by_contra w830813
    have hz' : z ∈ closure B \ N := ⟨subset_closure hz.1, w830813⟩
    rw [h] at hz'
    exact hz'
  · obtain ⟨z0, w333658, w159613⟩ := hK'.exists_isMinOn h hcont.norm.continuousOn
    have hpos : 0 < ‖w282760 a z0‖ := by
      rw [norm_pos_iff]
      intro h0
      exact w333658.2 (w579418 z0 (w881652 w333658.1) h0)
    refine ⟨min ‖w282760 a z0‖ 1, lt_min hpos one_pos, min_le_right _ _, fun z hz => ?_⟩
    by_contra w830813
    have hm : ‖w282760 a z0‖ ≤ ‖w282760 a z‖ :=
      isMinOn_iff.mp w159613 z ⟨subset_closure hz.1, w830813⟩
    have hlt : ‖w282760 a z‖ < ‖w282760 a z0‖ := lt_of_lt_of_le hz.2 (min_le_left _ _)
    exact absurd hm (not_le.mpr hlt)

theorem w833225 (ε : ℝ) :
    ENNReal.ofReal (Real.pi * ε ^ 2) * 3 ≤ ENNReal.ofReal (ε ^ 2) * 10 := by
  have h1 : ENNReal.ofReal (Real.pi * ε ^ 2 * 3) = ENNReal.ofReal (Real.pi * ε ^ 2) * 3 := by
    rw [ENNReal.ofReal_mul (p := Real.pi * ε ^ 2) (q := 3) (by positivity), ENNReal.ofReal_ofNat]
  have h2 : ENNReal.ofReal (ε ^ 2 * 10) = ENNReal.ofReal (ε ^ 2) * 10 := by
    rw [ENNReal.ofReal_mul (p := ε ^ 2) (q := 10) (by positivity), ENNReal.ofReal_ofNat]
  rw [← h1, ← h2]
  apply ENNReal.ofReal_le_ofReal
  have hπ : Real.pi < 10 / 3 := by
    have := Real.pi_lt_d2
    norm_num at this ⊢
    linarith
  nlinarith [hπ, sq_nonneg ε]

theorem v044035 : w934618 := by
  intro w537204 w752587 _ w005637 w250234
  obtain ⟨c, hc⟩ := w250234
  refine ⟨10 * c, ?_⟩
  intro n Y _ _ C a B φ f M hC hB hBc w881652 hφ hf hM
  have w686596 : C.w265654 := w537204.germ (n + 1) Y C hC
  have w541748 : B ⊆ C.base := subset_closure.trans w881652
  have hφc : ContinuousOn φ C.v202846 := (w686596.smooth ℝ φ hφ.1).1
  have w363611 : ContinuousOn (φ + C.α) C.v202846 :=
    hφc.add (w182259 C hC.cont).continuousOn
  obtain ⟨N, g, w194282, w794069, w399185, hg, hgf, w906147⟩ := w005637 n Y C a (φ + C.α) f hC w363611 hf
  have hell : Continuous (w282760 a) :=
    continuous_iff_continuousAt.2 fun z => ((w752587 n a).1 z).1.continuousAt
  obtain ⟨ε, hε, w316566, w619914⟩ := w253431 a B N C.base hBc w881652 w194282 w399185 hell
  set S := B ∩ {z | ‖w282760 a z‖ < ε} with hS
  have hSo : IsOpen S := hB.1.inter (isOpen_lt hell.norm continuous_const)
  have w310109 : S ⊆ C.base := w619914.trans w794069
  have hCB : (C.v243971 B).w767388 := w686596.restrict B hB.1 w541748
  have hCS : (C.v243971 S).w767388 := w686596.restrict S hSo w310109
  have w226095 : (C.v243971 N).w767388 := w686596.restrict N w194282 w794069
  have w173316 : (C.v243971 N).w265654 := w537204.germ (n + 1) Y (C.v243971 N) w226095
  have w090980 : (C.v243971 S).w370008 := w537204.mass (n + 1) Y (C.v243971 S) hCS
  have w783857 : ContinuousOn g (C.v243971 N).v202846 :=
    (w173316.smooth ℂ g (w173316.w499379 g hg).1).1
  have hwc : ContinuousOn (wt g (φ + C.α)) (C.v243971 S).v202846 := by
    have hsub : (C.v243971 S).v202846 ⊆ (C.v243971 N).v202846 := fun x hx => w619914 hx
    have w117265 : (C.v243971 S).v202846 ⊆ C.v202846 := fun x hx => w310109 hx
    unfold wt
    exact ENNReal.continuous_ofReal.comp_continuousOn
      (((w783857.mono hsub).norm.pow 2).mul (w363611.mono w117265).neg.rexp)
  have w749115 : ∫⁻ x in (C.v243971 B).p ⁻¹' ((C.v243971 B).base ∩ {z | ‖w282760 a z‖ < ε}),
      wt g (φ + (C.v243971 B).α) x ∂(C.v243971 B).μ ≤
        ENNReal.ofReal (ε ^ 2) * ((10 * M : ℝ≥0) : ℝ≥0∞) := by
    have := hC.borel
    have w898539 : MeasurableSet (C.p ⁻¹' S) := (hSo.preimage hC.cont).measurableSet
    have hμ : ((C.v243971 B).μ).restrict
        ((C.v243971 B).p ⁻¹' ((C.v243971 B).base ∩ {z | ‖w282760 a z‖ < ε})) =
          (C.v243971 S).μ := by
      show (C.μ.restrict (C.p ⁻¹' B)).restrict (C.p ⁻¹' S) = C.μ.restrict (C.p ⁻¹' S)
      rw [Measure.restrict_restrict w898539, inter_eq_left.2 (preimage_mono inter_subset_left)]
    rw [hμ]
    refine (w090980.fibre _ hwc).trans_le ?_
    calc ∫⁻ ξ in (C.v243971 S).base, ∑' x : (C.v243971 S).p ⁻¹' {ξ}, wt g (φ + C.α) x
        ≤ ∫⁻ ξ in S, 3 * ∑' x : C.p ⁻¹' {v602423 a (Fin.tail ξ)}, wt f (φ + C.α) x :=
          setLIntegral_mono' hSo.measurableSet fun ξ hξ => w906147 ξ (w619914 hξ)
      _ ≤ ∫⁻ ξ in {z | ‖w282760 a z‖ < ε},
            3 * ∑' x : C.p ⁻¹' {v602423 a (Fin.tail ξ)}, wt f (φ + C.α) x :=
          lintegral_mono_set inter_subset_right
      _ ≤ ENNReal.ofReal (Real.pi * ε ^ 2) *
            ∫⁻ η, 3 * ∑' x : C.p ⁻¹' {v602423 a η}, wt f (φ + C.α) x :=
          (w752587 n a).2.2 (fun η => 3 * ∑' x : C.p ⁻¹' {v602423 a η}, wt f (φ + C.α) x) ε
      _ = ENNReal.ofReal (Real.pi * ε ^ 2) * (3 * C.w632355 a (wt f (φ + C.α))) :=
          congrArg (fun t => ENNReal.ofReal (Real.pi * ε ^ 2) * t)
            (lintegral_const_mul' 3 _ (by norm_num))
      _ ≤ ENNReal.ofReal (Real.pi * ε ^ 2) * (3 * M) := by gcongr
      _ = ENNReal.ofReal (Real.pi * ε ^ 2) * 3 * M := by ring
      _ ≤ ENNReal.ofReal (ε ^ 2) * 10 * M := mul_le_mul_of_nonneg_right (w833225 ε) zero_le
      _ = ENNReal.ofReal (ε ^ 2) * ((10 * M : ℝ≥0) : ℝ≥0∞) := by push_cast; ring
  have w540535 : (C.v243971 B).w969028 φ :=
    ⟨fun x hx => hφ.1 x (w541748 hx), fun x hx v => hφ.2 x (w541748 hx) v⟩
  have w044020 : ((C.v243971 B).v243971 ((C.v243971 B).base ∩ {z | ‖w282760 a z‖ < ε})).w750543 g :=
    fun x hx => hg x (w619914 hx)
  obtain ⟨F, hF, hFg, w365760⟩ :=
    hc n Y (C.v243971 B) a φ g ε (10 * M) hCB hB w540535 hε w316566 w044020 w749115
  refine ⟨F, hF, fun x hxB hx0 => (hFg x hxB hx0).trans (hgf x (w541748 hxB) hx0), ?_⟩
  calc ∫⁻ x in C.p ⁻¹' B, wt F (φ + 2 • C.α) x ∂C.μ
      = ∫⁻ x, wt F (φ + 2 • (C.v243971 B).α) x ∂(C.v243971 B).μ := rfl
    _ ≤ c * ENNReal.ofReal (1 + w142498 a) * ((10 * M : ℝ≥0) : ℝ≥0∞) := w365760
    _ = ((10 * c : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (1 + w142498 a) * M := by push_cast; ring

end w678505

theorem w678505 : w934618 := by
  exact _root_.w439130.w705092.v651840.w678505.v044035

end w439130.w705092.v651840
