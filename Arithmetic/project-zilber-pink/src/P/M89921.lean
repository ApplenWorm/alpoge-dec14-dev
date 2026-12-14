module
public import P.M30483
public import P.M05796
public import P.M52273
public import P.M63448
public import P.M73593
public import P.M38826

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L) {sc : w816080} {β : L ≃ₐ[ℚ] L}


private theorem w577445 {p : ℕ} [Fact p.Prime] (hW : w356041) {lo : ℝ} (hlo : lo ≤ p) {n : ℕ}
    {a b : ℕ → ℝ → ℝ≥0} (ha : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo) (hb : ∀ m μ, b m μ ≠ 0 → 1 < μ ∧ μ < lo) :
    Cone.v376252 p n a b = w081091 n a b := by
  unfold Cone.v376252 w081091
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [w723703 hW hlo (ha m), w723703 hW hlo (hb m)]
  unfold w357961.w560388.w025060
  refine w203020 fun μ hμ => ?_
  have h := (ha m μ (by rintro h; simp [h] at hμ))
  exact ⟨h.1, lt_of_lt_of_le h.2 hlo⟩

private theorem w957713 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (hm : ∀ m, Measurable (a m)) (h1 : ∀ m μ, a m μ ≤ 1)
    {Y : ℝ} (hY : 1 ≤ Y) (hs : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < Y) : w081091 n a a ≤ n * Real.log Y := by
  unfold w081091
  have key : ∀ m, ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a m μ / μ ≤ Real.log Y := by
    intro m
    have hg : Integrable ((Set.Ioo (1 : ℝ) Y).indicator fun μ => μ⁻¹) (volume.restrict (Set.Ioi 0)) := by
      refine (IntegrableOn.integrable_indicator ?_ measurableSet_Ioo).restrict
      exact ((continuousOn_inv₀.mono fun μ (hμ : μ ∈ Set.Icc (1 : ℝ) Y) =>
        (ne_of_gt (by linarith [hμ.1]))).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
    calc ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a m μ / μ
        ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioo (1 : ℝ) Y).indicator (fun μ => μ⁻¹) μ := by
          refine integral_mono_of_nonneg ?_ hg ?_
          · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
            exact div_nonneg (mul_nonneg (a m μ).2 (a m μ).2) (le_of_lt hμ)
          · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
            by_cases h : a m μ = 0
            · simp only [h, NNReal.coe_zero, zero_mul, zero_div]
              exact Set.indicator_nonneg (fun x hx => inv_nonneg.2 (le_of_lt (zero_lt_one.trans hx.1))) μ
            · dsimp only
              rw [Set.indicator_of_mem (show μ ∈ Set.Ioo (1 : ℝ) Y from hs m μ h)]
              have hμ0 : (0 : ℝ) < μ := hμ
              have w350689 : (a m μ : ℝ) ≤ 1 := by exact_mod_cast h1 m μ
              rw [div_eq_mul_inv]
              calc (a m μ : ℝ) * a m μ * μ⁻¹ ≤ 1 * 1 * μ⁻¹ := by
                    gcongr
                _ = μ⁻¹ := by ring
      _ = Real.log Y := by
          rw [setIntegral_indicator measurableSet_Ioo, Set.Ioi_inter_Ioo]
          rw [show max (0 : ℝ) 1 = 1 by norm_num, ← integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le hY, integral_inv_of_pos one_pos (by linarith), div_one]
  calc ∑ m ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a m μ / μ
      ≤ ∑ _m ∈ Finset.range n, Real.log Y := Finset.sum_le_sum fun m _ => key m
    _ = n * Real.log Y := by simp

theorem w178017.w514595.w099495 {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.w514595 sc β q a)
    {X : w131897 → w778835 w.D q} (hX : w369767 X) : |w225675 (J.Y X) ^ 2 - w081091 sc.n a a| ≤ 100 * sc.e * sc.T := by
  obtain ⟨P, w572634, hP⟩ := v052466.w953472.exists sc.ω (J.names X hX) sc.w061857
  obtain ⟨E, hE⟩ := J.w624427 w hX P w572634
  have hd := hP E (hE.mono (by linarith [sc.w282656]))
  have h7 := sc.ω.w899016 P w572634
  have hlo : sc.lo ≤ (P : ℝ) := (sc.w694196 P w572634).1
  have hc : w225675 (w.v886128.v439092 P sc.n a E) ^ 2 = w081091 sc.n a a := by
    rw [← w206583, w.w747061 P h7 J.w321324 J.w321324 hE.1, w577445 w.w012600 hlo J.supp J.supp]
  have w722820 : 1 ≤ sc.Y := by
    have : (7 : ℝ) ≤ P := by exact_mod_cast h7
    linarith [(sc.w694196 P w572634).2]
  have hs : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h =>
    ⟨(J.supp m μ h).1, by linarith [(J.supp m μ h).2, (sc.w694196 P w572634).1, (sc.w694196 P w572634).2]⟩
  have w060250 : w081091 sc.n a a ≤ sc.T := (w957713 J.w321324.1 J.le_one w722820 hs).trans sc.w746105
  have hxc : |w225675 (J.Y X) - w225675 (w.v886128.v439092 P sc.n a E)| ≤ sc.e := by
    rw [← (w.w986725 (J.w131364 w572634) (J.Y X)).2]
    exact (abs_dist_sub_le _ _ 0).trans hd
  have w251034 : w225675 (w.v886128.v439092 P sc.n a E) ≤ √sc.T := by
    rw [← Real.sqrt_sq (w603083 _)]
    exact Real.sqrt_le_sqrt (hc ▸ w060250)
  have he1 : sc.e ≤ 1 := sc.w061857.le
  rw [← hc]
  exact w740247 (w603083 _) (w603083 _) hxc w251034 sc.w126749 he1 sc.w487912

theorem w178017.w514595.w847700 {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.w514595 sc β q a) {X : w131897 → w778835 w.D q}
    (hX : w369767 X) : w225675 (J.Y X) ≤ 2 * √sc.T := by
  have h := J.w099495 w hX
  obtain ⟨P, w572634, -⟩ := v052466.w953472.exists sc.ω (J.names X hX) sc.w061857
  have h7 : (7 : ℝ) ≤ P := by exact_mod_cast sc.ω.w899016 P w572634
  have w722820 : 1 ≤ sc.Y := by linarith [(sc.w694196 P w572634).2]
  have hs : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h' =>
    ⟨(J.supp m μ h').1, by linarith [(J.supp m μ h').2, (sc.w694196 P w572634).1, (sc.w694196 P w572634).2]⟩
  have w060250 : w081091 sc.n a a ≤ sc.T := (w957713 J.w321324.1 J.le_one w722820 hs).trans sc.w746105
  have w404670 : 0 < sc.T := by linarith [sc.w487912]
  have hsq : w225675 (J.Y X) ^ 2 ≤ (2 * √sc.T) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt w404670.le]
    have w251178 : sc.e * sc.T ≤ 1 := by
      have := mul_le_mul_of_nonneg_right sc.w174030 w404670.le
      rwa [div_mul_cancel₀ 1 w404670.ne'] at this
    linarith [le_abs_self (w225675 (J.Y X) ^ 2 - w081091 sc.n a a), sc.w487912]
  exact (pow_le_pow_iff_left₀ (w603083 _) (by positivity) (by norm_num)).1 hsq

theorem w178017.w514595.w366186 {q : ℕ} [NeZero q] {a a' : ℕ → ℝ → ℝ≥0} (J : w.w514595 sc β q a)
    (hc : w.w809109 ≤ sc.T) (J' : w.w514595 sc β q a') {X : w131897 → w778835 w.D q} (hX : w369767 X) :
    |w530770 (J.Y X) (J'.Y X) - w081091 sc.n a a'| ≤ 100 * sc.e * sc.T := by
  have he := sc.w126749
  have he1 := sc.w424259
  have hT := sc.w487912
  have hτ := sc.w282656
  have good : ∀ P ∈ sc.ω.S, ∀ E : w131897 → ZMod ((P : ℕ) ^ sc.n), w.w625872 P sc.n (sc.τ / 10) E (w.w623945 β X) →
      w225675 (w.v886128.v439092 P sc.n a E) ^ 2 = w081091 sc.n a a ∧
        w225675 (w.v886128.v439092 P sc.n a' E) ^ 2 = w081091 sc.n a' a' ∧
        dist (w.v886128.v439092 P sc.n a E) (w.v886128.v439092 P sc.n a' E) ^ 2 =
          w081091 sc.n a a + w081091 sc.n a' a' - 2 * w081091 sc.n a a' := by
    intro P hP E hE
    have h7 := sc.ω.w899016 P hP
    have hlo : sc.lo ≤ (P : ℝ) := (sc.w694196 P hP).1
    have hu := hE.1
    have e1 : w225675 (w.v886128.v439092 P sc.n a E) ^ 2 = w081091 sc.n a a := by
      rw [← w206583, w.w747061 P h7 J.w321324 J.w321324 hu, w577445 w.w012600 hlo J.supp J.supp]
    have e2 : w225675 (w.v886128.v439092 P sc.n a' E) ^ 2 = w081091 sc.n a' a' := by
      rw [← w206583, w.w747061 P h7 J'.w321324 J'.w321324 hu, w577445 w.w012600 hlo J'.supp J'.supp]
    have w694113 : w530770 (w.v886128.v439092 P sc.n a E) (w.v886128.v439092 P sc.n a' E) = w081091 sc.n a a' := by
      rw [w.w747061 P h7 J.w321324 J'.w321324 hu, w577445 w.w012600 hlo J.supp J'.supp]
    refine ⟨e1, e2, ?_⟩
    rw [v758105, e1, e2, w694113]
  have hM := v052466.w953472.v873474 sc.ω (J.names X hX) (J'.names X hX)
  obtain ⟨P0, hP0, w595136⟩ := v052466.w953472.exists sc.ω hM (by linarith)
  obtain ⟨w465394, w076856⟩ := J.w624427 w hX P0 hP0
  obtain ⟨g1, g2, w731638⟩ := good P0 hP0 w465394 w076856
  have hQ : sc.ω.w953472 (sc.e + sc.e) fun P => dist (w.v040221 P (J.Y X)) (w.v040221 P (J'.Y X)) ≤
      dist (w.v886128.v439092 P0 sc.n a w465394) (w.v886128.v439092 P0 sc.n a' w465394) + 2 * sc.e := by
    refine v052466.w953472.mono sc.ω hM le_rfl fun P hP hPQ => ?_
    obtain ⟨E, hE⟩ := J.w624427 w hX P hP
    obtain ⟨-, -, w207706⟩ := good P hP E hE
    have w758293 : dist (w.v886128.v439092 P sc.n a E) (w.v886128.v439092 P sc.n a' E) =
        dist (w.v886128.v439092 P0 sc.n a w465394) (w.v886128.v439092 P0 sc.n a' w465394) := by
      rw [← Real.sqrt_sq dist_nonneg, w207706, ← w731638, Real.sqrt_sq dist_nonneg]
    have d1 := hPQ.1 E (hE.mono (by linarith))
    have d2 := hPQ.2 E (hE.mono (by linarith))
    have t1 := dist_triangle_right (w.v040221 P (J.Y X)) (w.v040221 P (J'.Y X)) (w.v886128.v439092 P sc.n a' E)
    have t2 := dist_triangle (w.v040221 P (J.Y X)) (w.v886128.v439092 P sc.n a E) (w.v886128.v439092 P sc.n a' E)
    calc dist (w.v040221 P (J.Y X)) (w.v040221 P (J'.Y X))
        ≤ dist (w.v040221 P (J.Y X)) (w.v886128.v439092 P sc.n a' E) + dist (w.v040221 P (J'.Y X)) (w.v886128.v439092 P sc.n a' E) := t1
      _ ≤ (dist (w.v040221 P (J.Y X)) (w.v886128.v439092 P sc.n a E) +
            dist (w.v886128.v439092 P sc.n a E) (w.v886128.v439092 P sc.n a' E)) +
            dist (w.v040221 P (J'.Y X)) (w.v886128.v439092 P sc.n a' E) := add_le_add_left t2 _
      _ ≤ (sc.e + dist (w.v886128.v439092 P0 sc.n a w465394) (w.v886128.v439092 P0 sc.n a' w465394)) + sc.e :=
          add_le_add (add_le_add d1 w758293.le) d2
      _ = dist (w.v886128.v439092 P0 sc.n a w465394) (w.v886128.v439092 P0 sc.n a' w465394) + 2 * sc.e := by ring
  have w974735 := w.w754733 sc (J.approx X hX) (J'.approx X hX) J.w131364 hc (by linarith) hQ
  have d1 := w595136.1 w465394 (w076856.mono (by linarith))
  have d2 := w595136.2 w465394 (w076856.mono (by linarith))
  have w418967 := w.w412318 P0 (J.Y X) (J'.Y X)
  have w800715 : dist (w.v886128.v439092 P0 sc.n a w465394) (w.v886128.v439092 P0 sc.n a' w465394) - 2 * sc.e ≤ dist (J.Y X) (J'.Y X) := by
    have w823203 : dist (w.v886128.v439092 P0 sc.n a w465394) (w.v886128.v439092 P0 sc.n a' w465394) ≤
        dist (w.v040221 P0 (J.Y X)) (w.v886128.v439092 P0 sc.n a w465394) + dist (w.v040221 P0 (J.Y X)) (w.v040221 P0 (J'.Y X)) +
          dist (w.v040221 P0 (J'.Y X)) (w.v886128.v439092 P0 sc.n a' w465394) := by
      have := dist_triangle4 (w.v886128.v439092 P0 sc.n a w465394) (w.v040221 P0 (J.Y X)) (w.v040221 P0 (J'.Y X))
        (w.v886128.v439092 P0 sc.n a' w465394)
      rwa [dist_comm (w.v886128.v439092 P0 sc.n a w465394) (w.v040221 P0 (J.Y X))] at this
    linarith
  have hx : |w225675 (J.Y X) - w225675 (w.v886128.v439092 P0 sc.n a w465394)| ≤ sc.e := by
    rw [← (w.w986725 (J.w131364 hP0) (J.Y X)).2]
    exact (abs_dist_sub_le _ _ 0).trans d1
  have hy : |w225675 (J'.Y X) - w225675 (w.v886128.v439092 P0 sc.n a' w465394)| ≤ sc.e := by
    rw [← (w.w986725 (J.w131364 hP0) (J'.Y X)).2]
    exact (abs_dist_sub_le _ _ 0).trans d2
  have h7 : (7 : ℝ) ≤ P0 := by exact_mod_cast sc.ω.w899016 P0 hP0
  have w722820 : 1 ≤ sc.Y := by linarith [(sc.w694196 P0 hP0).2]
  have w060250 : ∀ {b : ℕ → ℝ → ℝ≥0}, w.w514595 sc β q b → w081091 sc.n b b ≤ sc.T := fun {b} K =>
    (w957713 K.w321324.1 K.le_one w722820 fun m μ h' =>
      ⟨(K.supp m μ h').1, by linarith [(K.supp m μ h').2, (sc.w694196 P0 hP0).1, (sc.w694196 P0 hP0).2]⟩).trans
      sc.w746105
  have w659897 : 10 ≤ √sc.T := by
    rw [show (10 : ℝ) = √(10 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have w941848 : √sc.T ≤ sc.T / 10 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ sc.T by linarith)]
  have hcs : ∀ {c : ℝ}, 0 ≤ c → c ^ 2 ≤ sc.T → c ≤ √sc.T := fun {c} hc h => by
    rw [← Real.sqrt_sq hc]; exact Real.sqrt_le_sqrt h
  have hcx := hcs (w603083 _) (g1 ▸ w060250 J)
  have w924030 := hcs (w603083 _) (g2 ▸ w060250 J')
  have hD : dist (w.v886128.v439092 P0 sc.n a w465394) (w.v886128.v439092 P0 sc.n a' w465394) ≤ 2 * √sc.T := by
    have := dist_triangle (w.v886128.v439092 P0 sc.n a w465394) 0 (w.v886128.v439092 P0 sc.n a' w465394)
    rw [dist_comm 0] at this
    exact this.trans (by unfold w225675 at hcx w924030; linarith)
  have hd : |dist (J.Y X) (J'.Y X) - dist (w.v886128.v439092 P0 sc.n a w465394) (w.v886128.v439092 P0 sc.n a' w465394)| ≤ 15 * sc.e :=
    abs_le.2 ⟨by linarith, by linarith⟩
  have w279451 := w547615 (w603083 _) (w603083 _) hx hcx (by linarith)
  have w397505 := w547615 (w603083 _) (w603083 _) hy w924030 (by linarith)
  have w236842 := w547615 dist_nonneg dist_nonneg hd hD (by linarith)
  have hip : w530770 (J.Y X) (J'.Y X) = (w225675 (J.Y X) ^ 2 + w225675 (J'.Y X) ^ 2 - dist (J.Y X) (J'.Y X) ^ 2) / 2 := rfl
  have w161552 : w081091 sc.n a a' = (w225675 (w.v886128.v439092 P0 sc.n a w465394) ^ 2 + w225675 (w.v886128.v439092 P0 sc.n a' w465394) ^ 2 -
      dist (w.v886128.v439092 P0 sc.n a w465394) (w.v886128.v439092 P0 sc.n a' w465394) ^ 2) / 2 := by rw [g1, g2, w731638]; ring
  rw [hip, w161552]
  have w162504 : sc.e * √sc.T ≤ sc.e * (sc.T / 10) := mul_le_mul_of_nonneg_left w941848 he.le
  have w251178 : 100 * sc.e ≤ sc.e * sc.T := by nlinarith
  rw [abs_le] at w279451 w397505 w236842 ⊢
  constructor <;> linarith [w279451.1, w279451.2, w397505.1, w397505.2, w236842.1, w236842.2]

theorem w178017.w514595.w642359 {q q' : ℕ} [NeZero q] [NeZero q'] {a : ℕ → ℝ → ℝ≥0} (J : w.w514595 sc β q a)
    (hc : w.w809109 ≤ sc.T) (J' : w.w514595 sc β q' a) {X : w131897 → w778835 w.D q} {X' : w131897 → w778835 w.D q'} (hX : w369767 X)
    (hX' : w369767 X') (h : v780494 (fun o => w.w623945 β X o ≠ w.w623945 β X' o) ≤ sc.τ / 2) :
    dist (J.Y X) (J'.Y X') ≤ 20 * sc.e := by
  have hτ := sc.w282656
  have hM := v052466.w953472.v873474 sc.ω (J.names X hX) (J'.names X' hX')
  have hQ : sc.ω.w953472 (sc.e + sc.e) fun P => dist (w.v040221 P (J.Y X)) (w.v040221 P (J'.Y X')) ≤ 2 * sc.e := by
    refine v052466.w953472.mono sc.ω hM le_rfl fun P hP hPQ => ?_
    obtain ⟨E, hE⟩ := J.w624427 w hX P hP
    have d1 := hPQ.1 E (hE.mono (by linarith))
    have d2 := hPQ.2 E ((hE.w043208 h).mono (by linarith))
    calc dist (w.v040221 P (J.Y X)) (w.v040221 P (J'.Y X'))
        ≤ dist (w.v040221 P (J.Y X)) (w.v886128.v439092 P sc.n a E) + dist (w.v040221 P (J'.Y X')) (w.v886128.v439092 P sc.n a E) :=
          dist_triangle_right _ _ _
      _ ≤ sc.e + sc.e := add_le_add d1 d2
      _ = 2 * sc.e := by ring
  have := w.w754733 sc (J.approx X hX) (J'.approx X' hX') J.w131364 hc
    (by linarith [sc.w424259]) hQ
  linarith [sc.w126749]

theorem w178017.w514595.w979577 {q q' : ℕ} [NeZero q] [NeZero q'] {a : ℕ → ℝ → ℝ≥0}
    (J : w.w514595 sc β q a) (hc : w.w809109 ≤ sc.T) (J' : w.w514595 sc β q' a) {X : w131897 → w778835 w.D q}
    {X' : w131897 → w778835 w.D q'} (hX : w369767 X) (hX' : w369767 X') {τ₀ : ℝ} (w242663 : τ₀ ≤ 1 / 4)
    (h : v780494 (fun o => w.w623945 β X o ≠ w.w623945 β X' o) ≤ τ₀) :
    dist (J.Y X) (J'.Y X') ≤ 20 * sc.e + 20 * w176568 (2 * τ₀ + 2 * sc.τ) sc.T := by
  have hτ := sc.w282656
  have he := sc.w126749
  have he1 := sc.w424259
  have hT := sc.w487912
  have w163972 : 0 ≤ τ₀ := le_trans (by unfold v780494; exact measureReal_nonneg) h
  have hτ1 : sc.τ ≤ 1 / 100 := by
    have h0 : 0 ≤ sc.e / sc.T := by positivity
    have h1 : sc.e / sc.T ≤ 1 / 100 := (div_le_self he.le (by linarith)).trans he1
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.w840497
      _ ≤ (sc.e / sc.T) ^ 1 := pow_le_pow_of_le_one h0 (by linarith) (by norm_num)
      _ ≤ 1 / 100 := by simpa using h1
  have w029106 : 0 ≤ w176568 (2 * τ₀ + 2 * sc.τ) sc.T := Real.sqrt_nonneg _
  have hcone : ∀ P ∈ sc.ω.S, ∀ E E' : w131897 → ZMod ((P : ℕ) ^ sc.n), w.w625872 P sc.n (sc.τ / 10) E (w.w623945 β X) →
      w.w625872 P sc.n (sc.τ / 10) E' (w.w623945 β X') →
        dist (w.v886128.v439092 P sc.n a E) (w.v886128.v439092 P sc.n a E') ≤ 20 * w176568 (2 * τ₀ + 2 * sc.τ) sc.T := by
    intro P hP E E' hE w745764
    have hP0 : (0 : ℝ) < P := by exact_mod_cast P.2.pos
    have w683593 : sc.n * Real.log P ≤ sc.T :=
      (mul_le_mul_of_nonneg_left (Real.log_le_log hP0 (sc.w694196 P hP).2) (Nat.cast_nonneg _)).trans sc.w746105
    have hpr : v780494 (fun o => E o ≠ E' o) ≤ sc.τ / 10 + τ₀ + sc.τ / 10 := w178017.w625872.w652197 (hE.w043208 h) w745764
    by_cases hx : 2 * τ₀ + 2 * sc.τ ≤ 1 / 2
    · have := w.v886128.w358116 P J.w321324 J.le_one hE.1 w745764.1 (hpr.trans (by linarith)) hx w683593
      linarith
    · have hd := w.v886128.w358116 P J.w321324 J.le_one hE.1 w745764.1 (τ₀ := 1 / 2)
        (hpr.trans (by linarith)) le_rfl w683593
      have w117673 : w176568 (1 / 2) sc.T ≤ √sc.T := by
        unfold w176568
        refine Real.sqrt_le_sqrt ?_
        have := Real.binEntropy_le_log_two (p := 1 / 2)
        linarith [Real.log_two_lt_d9]
      have w429335 : √sc.T ≤ 5 * √(sc.T / 2) := by
        have h1 : √sc.T ≤ √(25 * (sc.T / 2)) := Real.sqrt_le_sqrt (by linarith)
        rwa [Real.sqrt_mul (by norm_num), show √(25 : ℝ) = 5 by
          rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h1
      have w800715 : √(sc.T / 2) ≤ w176568 (2 * τ₀ + 2 * sc.τ) sc.T := by
        unfold w176568
        refine Real.sqrt_le_sqrt ?_
        have hb := Real.binEntropy_nonneg (p := 2 * τ₀ + 2 * sc.τ) (by linarith) (by linarith)
        nlinarith
      linarith
  have hM := v052466.w953472.v873474 sc.ω (J.names X hX) (J'.names X' hX')
  have hQ : sc.ω.w953472 (sc.e + sc.e) fun P => dist (w.v040221 P (J.Y X)) (w.v040221 P (J'.Y X')) ≤
      2 * sc.e + 20 * w176568 (2 * τ₀ + 2 * sc.τ) sc.T := by
    refine v052466.w953472.mono sc.ω hM le_rfl fun P hP hPQ => ?_
    obtain ⟨E, hE⟩ := J.w624427 w hX P hP
    obtain ⟨E', w745764⟩ := J'.w624427 w hX' P hP
    have d1 := hPQ.1 E (hE.mono (by linarith))
    have d2 := hPQ.2 E' (w745764.mono (by linarith))
    have t1 := dist_triangle_right (w.v040221 P (J.Y X)) (w.v040221 P (J'.Y X')) (w.v886128.v439092 P sc.n a E')
    have t2 := dist_triangle (w.v040221 P (J.Y X)) (w.v886128.v439092 P sc.n a E) (w.v886128.v439092 P sc.n a E')
    calc dist (w.v040221 P (J.Y X)) (w.v040221 P (J'.Y X'))
        ≤ dist (w.v040221 P (J.Y X)) (w.v886128.v439092 P sc.n a E') + dist (w.v040221 P (J'.Y X')) (w.v886128.v439092 P sc.n a E') := t1
      _ ≤ (dist (w.v040221 P (J.Y X)) (w.v886128.v439092 P sc.n a E) +
            dist (w.v886128.v439092 P sc.n a E) (w.v886128.v439092 P sc.n a E')) +
            dist (w.v040221 P (J'.Y X')) (w.v886128.v439092 P sc.n a E') := add_le_add_left t2 _
      _ ≤ (sc.e + 20 * w176568 (2 * τ₀ + 2 * sc.τ) sc.T) + sc.e :=
          add_le_add (add_le_add d1 (hcone P hP E E' hE w745764)) d2
      _ = 2 * sc.e + 20 * w176568 (2 * τ₀ + 2 * sc.τ) sc.T := by ring
  have := w.w754733 sc (J.approx X hX) (J'.approx X' hX') J.w131364 hc (by linarith) hQ
  linarith

end w883580.Field.v690086
