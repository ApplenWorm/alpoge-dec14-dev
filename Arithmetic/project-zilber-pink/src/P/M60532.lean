module

public import P.M98076
public import P.M97880

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w903466 w904492

variable {A : v746865} (P : Nat.Primes)

theorem w447233 {𝔟 : w657597 A.M} (h : 𝔟.w015542) (U : A.M.Sub Unit) {p : w637941 P × w637941 P} (hp : p ≠ 0) :
    (𝔟.v467638 (w657597.const U)).v857391 ≤ w322504.w553964 (M := (A.res P).M) ((w692982 P 𝔟).v892529 p ⊓ A.red P U) := by
  obtain ⟨hfin, -, -, hle⟩ := w516638 P h
  have hc : (𝔟.v467638 (w657597.const U)).w015542 := h.v467638 (w657597.w079396 U).1
  have hd : ((w692982 P 𝔟).v467638 (w657597.const (A.red P U))).w015542 := hfin.v467638 (w657597.w079396 _).1
  have hlg : ∀ e : ℕ, w322504.w553964 ((𝔟.v467638 (w657597.const U)).b e) ≤
      w322504.w553964 (((w692982 P 𝔟).v467638 (w657597.const (A.red P U))).b e) := by
    intro e
    rw [← A.w884336 P ((𝔟.v467638 (w657597.const U)).b e), ← w322504.w230914, ← w322504.w230914]
    apply w919496.w472769
    show A.red P (𝔟.b e ⊓ w904492.w264436 fun _ : Fin e => U) ≤
      (w692982 P 𝔟).b e ⊓ w904492.w264436 fun _ : Fin e => A.red P U
    refine le_inf (((A.red P).monotone inf_le_left).trans (hle e)) ?_
    exact ((A.red P).monotone inf_le_right).trans (v746865.w445812 P (fun _ : Fin e => U)).le
  have key : (𝔟.v467638 (w657597.const U)).v857391 ≤ ((w692982 P 𝔟).v467638 (w657597.const (A.red P U))).v857391 := by
    by_contra hlt
    push_neg at hlt
    have hconv := hc.v840176.sub hd.v840176
    have w745081 : Filter.Tendsto (fun e : ℕ => (e : ℝ) * ((𝔟.v467638 (w657597.const U)).v857391 -
        ((w692982 P 𝔟).v467638 (w657597.const (A.red P U))).v857391)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 hlt)
    have w619423 : Filter.Tendsto (fun e : ℕ => ((e : ℝ) * (𝔟.v467638 (w657597.const U)).v857391 -
        w322504.w553964 ((𝔟.v467638 (w657597.const U)).b e)) - ((e : ℝ) * ((w692982 P 𝔟).v467638 (w657597.const (A.red P U))).v857391 -
        w322504.w553964 (((w692982 P 𝔟).v467638 (w657597.const (A.red P U))).b e))) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono (fun e => by nlinarith [hlg e]) w745081
    exact not_tendsto_nhds_of_tendsto_atTop w619423 _ hconv
  calc (𝔟.v467638 (w657597.const U)).v857391 ≤ ((w692982 P 𝔟).v467638 (w657597.const (A.red P U))).v857391 := key
    _ ≤ w322504.w553964 (M := (A.res P).M) ((w692982 P 𝔟).v892529 p ⊓ (w657597.const (A.red P U)).v892529 p) :=
        w657597.w856078 _ _ hp
    _ = _ := by rw [w657597.w166962]

theorem w961822 {𝔟 : w657597 A.M} (h : 𝔟.w015542) {q : ℚ × ℚ} (hq : q ≠ 0) {p : w637941 P × w637941 P}
    (hp : p ≠ 0) {y : A.M.F} {ε b₀ b₁ : ℝ} (hb₀ : ∀ b ≤ b₀, y.step b = ⊤) (hb₁ : ∀ b, b₁ ≤ b → y.step b = ⊥)
    (w500537 : ∀ U ∈ Set.range y.step, w322504.w553964 (M := A.M) (𝔟.v892529 q ⊓ U) ≤ (𝔟.v467638 (w657597.const U)).v857391 + ε) :
    w530770 (w560912.v777704 (𝔟.v892529 q)) y ≤
      w530770 (w560912.v777704 ((w692982 P 𝔟).v892529 p)) (A.w420401 P y) + (MeasureTheory.volume (Set.Ioo b₀ b₁)).toReal * ε := by
  obtain ⟨-, hrk, -, -⟩ := w516638 P h
  have w107972 : val (𝔟.v892529 q) = val ((w692982 P 𝔟).v892529 p) := by
    rw [w322504.w230914, w322504.w230914, w657597.w453610 _ hq, w657597.w453610 _ hp, hrk]
  have hf := w560912.w047084.w164374 (𝔟.v892529 q) y
  have hg := w560912.w047084.w164374 ((w692982 P 𝔟).v892529 p) (A.w420401 P y)
  have hi : MeasureTheory.Integrable ((Set.Ioo b₀ b₁).indicator fun _ => ε) :=
    (MeasureTheory.integrable_indicator_iff measurableSet_Ioo).2 (MeasureTheory.integrableOn_const (by simp))
  have w167635 : ∀ b, (val (𝔟.v892529 q ⊓ y.step b) - if b ≤ 0 then val (𝔟.v892529 q) else 0) ≤
      (val ((w692982 P 𝔟).v892529 p ⊓ (A.w420401 P y).step b) - if b ≤ 0 then val ((w692982 P 𝔟).v892529 p) else 0) +
        (Set.Ioo b₀ b₁).indicator (fun _ => ε) b := by
    intro b
    have w424931 : (A.w420401 P y).step b = A.red P (y.step b) := by simp [v746865.w420401]
    rw [w424931, w107972]
    by_cases hlo : b ≤ b₀
    · have hnot : b ∉ Set.Ioo b₀ b₁ := fun hb => (not_lt.2 hlo) hb.1
      rw [hb₀ b hlo, A.w058615 P, inf_top_eq, inf_top_eq, w107972, Set.indicator_of_notMem hnot]
      simp
    · by_cases hhi : b₁ ≤ b
      · have hnot : b ∉ Set.Ioo b₀ b₁ := fun hb => (not_lt.2 hhi) hb.2
        rw [hb₁ b hhi, v746865.w516836 P, inf_bot_eq, inf_bot_eq, Set.indicator_of_notMem hnot]
        simp [w322504.w230914, w322504.w629957]
      · push_neg at hlo hhi
        rw [Set.indicator_of_mem (show b ∈ Set.Ioo b₀ b₁ from ⟨hlo, hhi⟩)]
        have h1 := w500537 (y.step b) ⟨b, rfl⟩
        have h2 := w447233 P h (y.step b) hp
        simp only [w322504.w230914]
        linarith
  rw [w560912.w047084.w881173, w560912.w047084.w881173]
  calc ∫ b, (val (𝔟.v892529 q ⊓ y.step b) - if b ≤ 0 then val (𝔟.v892529 q) else 0)
      ≤ ∫ b, ((val ((w692982 P 𝔟).v892529 p ⊓ (A.w420401 P y).step b) -
          if b ≤ 0 then val ((w692982 P 𝔟).v892529 p) else 0) + (Set.Ioo b₀ b₁).indicator (fun _ => ε) b) :=
        MeasureTheory.integral_mono hf (hg.add hi) w167635
    _ = _ := by
        rw [MeasureTheory.integral_add hg hi, MeasureTheory.integral_indicator_const _ measurableSet_Ioo]
        simp [MeasureTheory.Measure.real, smul_eq_mul]

theorem w230224 {k : ℕ} (D : w904492.v999155 A.M k) {p : w637941 P × w637941 P} (hp : p ≠ 0) {y : A.M.F}
    (hy : (Set.range y.step).Finite) : ∑ v, w530770 (D.z v) y ≤ w530770 (w520393 P D.v565840 p) (A.w420401 P y) := by
  obtain ⟨b₀, b₁, hb₀, hb₁⟩ := w361478 hy
  obtain ⟨a₀, ha₀⟩ := D.v565840.low
  obtain ⟨a₁, ha₁⟩ := D.v565840.high
  have htop : ∀ a ≤ a₀, D.v565840.step a = w657597.const ⊤ := fun a ha =>
    le_antisymm (w859788 _) (ha₀ ▸ D.v565840.anti ha)
  have hbot : ∀ a, a₁ ≤ a → D.v565840.step a = w657597.const ⊥ := fun a ha =>
    le_antisymm (ha₁ ▸ D.v565840.anti ha) (w995346 _)
  set w702044 := (MeasureTheory.volume (Set.Ioo b₀ b₁)).toReal
  set w490593 := (MeasureTheory.volume (Set.Ioo a₀ a₁)).toReal
  have w930635 : 0 ≤ w490593 := ENNReal.toReal_nonneg
  have w594884 : 0 ≤ w702044 := ENNReal.toReal_nonneg
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set ε := δ / (w490593 * w702044 + 1)
  have hε : 0 < ε := div_pos hδ (by positivity)
  have w000881 : ∀ᶠ s : OnePoint ℚ in Filter.cofinite, ∀ 𝔟 ∈ Set.range D.v565840.step, ∀ U ∈ Set.range y.step,
      w322504.w553964 (M := A.M) (𝔟.v892529 (w904492.v749107 s) ⊓ U) ≤ (𝔟.v467638 (w657597.const U)).v857391 + ε := by
    rw [Filter.eventually_all_finite D.v565840.fin]
    rintro 𝔟 ⟨a, rfl⟩
    rw [Filter.eventually_all_finite hy]
    intro U _
    have ht := w657597.v691101 (D.v565840.deg a) (w657597.w079396 U).1
    simp only [w657597.w166962] at ht
    exact ht.eventually (ge_mem_nhds (lt_add_of_pos_right _ hε))
  haveI : Infinite (OnePoint ℚ) := Infinite.of_injective _ OnePoint.coe_injective
  obtain ⟨s, hs⟩ := w000881.exists
  have hps := w420380 s
  have w850081 : (A.w420401 P y).v463997 = y.v463997 := (w357961.w080701.w194888 P y).1
  have hf := w560912.w047084.w527455 (D.v565840.v892529 (w904492.v749107 s)) y
  have hg := w560912.w047084.w527455 (w520393 P D.v565840 p) (A.w420401 P y)
  have hi : MeasureTheory.Integrable ((Set.Ioo a₀ a₁).indicator fun _ => w702044 * ε) :=
    (MeasureTheory.integrable_indicator_iff measurableSet_Ioo).2 (MeasureTheory.integrableOn_const (by simp))
  have w167635 : ∀ a, (w530770 (w560912.v777704 ((D.v565840.v892529 (w904492.v749107 s)).step a)) y - if a ≤ 0 then y.v463997 else 0) ≤
      (w530770 (w560912.v777704 ((w520393 P D.v565840 p).step a)) (A.w420401 P y) - if a ≤ 0 then (A.w420401 P y).v463997 else 0) +
        (Set.Ioo a₀ a₁).indicator (fun _ => w702044 * ε) a := by
    intro a
    have hc : (D.v565840.v892529 (w904492.v749107 s)).step a = (D.v565840.step a).v892529 (w904492.v749107 s) := by simp [w904492.w569116.v892529]
    rw [hc, w243467 P D.v565840 hp a, w850081]
    by_cases hlo : a ≤ a₀
    · have hnot : a ∉ Set.Ioo a₀ a₁ := fun ha => (not_lt.2 hlo) ha.1
      rw [htop a hlo, w657597.w166962, w337766 P hp, Set.indicator_of_notMem hnot,
        w560912.w047084.w259590, w560912.w047084.w259590, w850081]
      simp
    · by_cases hhi : a₁ ≤ a
      · have hnot : a ∉ Set.Ioo a₀ a₁ := fun ha => (not_lt.2 hhi) ha.2
        rw [hbot a hhi, w657597.w166962, w758268 P p, Set.indicator_of_notMem hnot, w560912.w390320,
          w560912.w390320, w468558, w468558]
        simp
      · push_neg at hlo hhi
        rw [Set.indicator_of_mem (show a ∈ Set.Ioo a₀ a₁ from ⟨hlo, hhi⟩)]
        have := w961822 P (D.v565840.deg a) hps hp hb₀ hb₁ (hs _ ⟨a, rfl⟩)
        linarith
  have w137697 : w530770 (D.v565840.v892529 (w904492.v749107 s)) y ≤ w530770 (w520393 P D.v565840 p) (A.w420401 P y) + w490593 * (w702044 * ε) := by
    rw [w560912.w047084.w447700, w560912.w047084.w447700 (w520393 P D.v565840 p)]
    calc _ ≤ ∫ a, ((w530770 (w560912.v777704 ((w520393 P D.v565840 p).step a)) (A.w420401 P y) -
            if a ≤ 0 then (A.w420401 P y).v463997 else 0) + (Set.Ioo a₀ a₁).indicator (fun _ => w702044 * ε) a) :=
          MeasureTheory.integral_mono hf (hg.add hi) w167635
      _ = _ := by
          rw [MeasureTheory.integral_add hg hi, MeasureTheory.integral_indicator_const _ measurableSet_Ioo]
          simp [MeasureTheory.Measure.real, smul_eq_mul, w490593]
  have w740289 : w490593 * (w702044 * ε) ≤ δ := by
    have : w490593 * (w702044 * ε) = δ * (w490593 * w702044 / (w490593 * w702044 + 1)) := by
      simp only [ε]; field_simp
    rw [this]
    have : w490593 * w702044 / (w490593 * w702044 + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    nlinarith
  calc ∑ v, w530770 (D.z v) y ≤ w530770 (D.v565840.v892529 (w904492.v749107 s)) y := w904492.v585129 D (w904492.v749107 s) hps y
    _ ≤ _ := w137697
    _ ≤ _ := by linarith

theorem w330547 {k : ℕ} (D : w904492.v999155 A.M k) {p : w637941 P × w637941 P} (hp : p ≠ 0) (y : A.M.F) :
    ∑ v, w530770 (D.z v) y ≤ w530770 (w520393 P D.v565840 p) (A.w420401 P y) := by
  have w418967 : LipschitzWith 1 (A.w420401 P) :=
    LipschitzWith.of_dist_le_mul fun y z => by simpa using w357961.w080701.w586893 P y z
  have hL : Continuous fun y : A.M.F => ∑ v, w530770 (D.z v) y :=
    continuous_finset_sum _ fun v _ => (w898450 (D.z v)).continuous
  have hR : Continuous fun y : A.M.F => w530770 (w520393 P D.v565840 p) (A.w420401 P y) :=
    (w898450 _).continuous.comp w418967.continuous
  have hC := isClosed_le hL hR
  have hsub : {y : A.M.F | (Set.range y.step).Finite} ⊆
      {y : A.M.F | ∑ v, w530770 (D.z v) y ≤ w530770 (w520393 P D.v565840 p) (A.w420401 P y)} :=
    fun y hy => w230224 P D hp hy
  have w264725 := (w560912.w524577.mono hsub).closure_eq
  rw [hC.closure_eq] at w264725
  have hy : y ∈ {y : A.M.F | ∑ v, w530770 (D.z v) y ≤ w530770 (w520393 P D.v565840 p) (A.w420401 P y)} := by
    rw [w264725]; exact Set.mem_univ y
  exact hy

end w883580
