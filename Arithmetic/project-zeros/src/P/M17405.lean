module
public import P.M18766
public import P.M91655
public import P.M07097
public import P.M03773
public import P.M07387
public import P.M71103
public import P.M93060
public import P.M76271
public import P.M87874

@[expose] public section

noncomputable section
namespace w883580.Field
open w357961 w903466 w904492

theorem w881953 {L : Type} [w694147 L] (x : w560912 L) :
    LipschitzWith (Real.toNNReal (w225675 x)) fun y : w560912 L => w530770 x y := by
  refine LipschitzWith.of_dist_le_mul fun y y' => ?_
  rw [Real.dist_eq, Real.coe_toNNReal _ (w603083 x)]
  exact w366186 x y y'

theorem w946187 {K : Type} [Field K] (s : OnePoint K) : w904492.v749107 s ≠ 0 := by
  induction s using OnePoint.rec with
  | infty => intro h; exact one_ne_zero (congrArg Prod.fst h : (1 : K) = 0)
  | coe a => intro h; exact one_ne_zero (congrArg Prod.snd h : (1 : K) = 0)

theorem w280740 {L : Type} [w694147 L] {y : w560912 L} (hy : (Set.range y.step).Finite) :
    ∃ b₀ b₁ : ℝ, (∀ b ≤ b₀, y.step b = ⊤) ∧ ∀ b, b₁ ≤ b → y.step b = ⊥ := by
  have hex : ∀ U ∈ Set.range y.step, ∃ a, y.step a = U := fun U hU => hU
  choose! f hf using hex
  set S := ∑ U ∈ hy.toFinset, |f U|
  have hle : ∀ a, |f (y.step a)| ≤ S := fun a =>
    Finset.single_le_sum (f := fun U => |f U|) (fun _ _ => abs_nonneg _) (by simp)
  refine ⟨-S, S, fun b hb => ?_, fun b hb => ?_⟩
  · refine le_antisymm le_top ?_
    rw [← y.top]
    refine iSup_le fun a => ?_
    have h1 : b ≤ f (y.step a) := by linarith [neg_abs_le (f (y.step a)), hle a]
    calc y.step a = y.step (f (y.step a)) := (hf _ ⟨a, rfl⟩).symm
      _ ≤ y.step b := y.anti h1
  · refine le_antisymm ?_ bot_le
    rw [← y.bot]
    refine le_iInf fun a => ?_
    have h1 : f (y.step a) ≤ b := by linarith [le_abs_self (f (y.step a)), hle a]
    calc y.step b ≤ y.step (f (y.step a)) := y.anti h1
      _ = y.step a := hf _ ⟨a, rfl⟩

theorem w711124 {K : Type} [Field K] {N : w322504.{0} K} (c : w569116 N) (p : K × K) (a : ℝ) :
    (c.v892529 p).step a = (c.step a).v892529 p := by
  show (c.w663251 p).w392085.step a = _
  rw [w023178.w120855]

namespace w507421
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : w322504.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : v640539 𝔽 O M P 𝔓} {ι : O →+* w637941 P} {R : w322504.{0} (w637941 P)}
  (Z : w507421 B ι R)

theorem w447233 {𝔟 : w657597 M} (h : 𝔟.w015542) (U : M.Sub Unit) {p : w637941 P × w637941 P} (hp : p ≠ 0) :
    (𝔟.v467638 (w657597.const U)).v857391 ≤ w322504.w553964 (M := R) ((Z.w692982 𝔟).v892529 p ⊓ Z.red U) := by
  have : Infinite 𝔽 := CharZero.infinite 𝔽
  have hc : (𝔟.v467638 (w657597.const U)).w015542 := h.v467638 (w657597.w079396 U).1
  obtain ⟨-, hrk, -, -⟩ := Z.w516638 hc
  have h1 : Z.w692982 (𝔟.v467638 (w657597.const U)) ≤ Z.w692982 𝔟 := Z.w098200 (w657597.w450681 _ _)
  have h2 : Z.w692982 (𝔟.v467638 (w657597.const U)) ≤ w657597.const (Z.red U) := by
    rw [← Z.w074322]; exact Z.w098200 (w657597.w013797 _ _)
  rw [← hrk, ← w657597.w453610 _ hp]
  apply w322504.w168669
  exact le_inf (w657597.v422210 h1 p) ((w657597.v422210 h2 p).trans (w657597.w166962 _ p).le)

theorem w961822 {𝔟 : w657597 M} (h : 𝔟.w015542) {q : 𝔽 × 𝔽} (hq : q ≠ 0) {p : w637941 P × w637941 P}
    (hp : p ≠ 0) {y : M.F} {ε b₀ b₁ : ℝ} (hb₀ : ∀ b ≤ b₀, y.step b = ⊤) (hb₁ : ∀ b, b₁ ≤ b → y.step b = ⊥)
    (w500537 : ∀ U ∈ Set.range y.step, w322504.w553964 (M := M) (𝔟.v892529 q ⊓ U) ≤ (𝔟.v467638 (w657597.const U)).v857391 + ε) :
    w530770 (w560912.v777704 (𝔟.v892529 q)) y ≤
      w530770 (w560912.v777704 ((Z.w692982 𝔟).v892529 p)) (Z.w420401 y) + (MeasureTheory.volume (Set.Ioo b₀ b₁)).toReal * ε := by
  obtain ⟨-, hrk, -, -⟩ := Z.w516638 h
  have w107972 : val (𝔟.v892529 q) = val ((Z.w692982 𝔟).v892529 p) := by
    rw [w322504.w230914, w322504.w230914, w657597.w453610 _ hq, w657597.w453610 _ hp, hrk]
  have hf := w560912.w047084.w164374 (𝔟.v892529 q) y
  have hg := w560912.w047084.w164374 ((Z.w692982 𝔟).v892529 p) (Z.w420401 y)
  have hi : MeasureTheory.Integrable ((Set.Ioo b₀ b₁).indicator fun _ => ε) :=
    (MeasureTheory.integrable_indicator_iff measurableSet_Ioo).2 (MeasureTheory.integrableOn_const (by simp))
  have w167635 : ∀ b, (val (𝔟.v892529 q ⊓ y.step b) - if b ≤ 0 then val (𝔟.v892529 q) else 0) ≤
      (val ((Z.w692982 𝔟).v892529 p ⊓ (Z.w420401 y).step b) - if b ≤ 0 then val ((Z.w692982 𝔟).v892529 p) else 0) +
        (Set.Ioo b₀ b₁).indicator (fun _ => ε) b := by
    intro b
    rw [Z.w345391, w107972]
    by_cases hlo : b ≤ b₀
    · have hnot : b ∉ Set.Ioo b₀ b₁ := fun hb => (not_lt.2 hlo) hb.1
      rw [hb₀ b hlo, Z.w771813, inf_top_eq, inf_top_eq, w107972, Set.indicator_of_notMem hnot]
      simp
    · by_cases hhi : b₁ ≤ b
      · have hnot : b ∉ Set.Ioo b₀ b₁ := fun hb => (not_lt.2 hhi) hb.2
        rw [hb₁ b hhi, Z.w516836, inf_bot_eq, inf_bot_eq, Set.indicator_of_notMem hnot]
        simp [w322504.w230914, w322504.w629957]
      · push Not at hlo hhi
        rw [Set.indicator_of_mem (show b ∈ Set.Ioo b₀ b₁ from ⟨hlo, hhi⟩)]
        have h1 := w500537 (y.step b) ⟨b, rfl⟩
        have h2 := Z.w447233 h (y.step b) hp
        simp only [w322504.w230914]
        linarith
  rw [w560912.w047084.w881173, w560912.w047084.w881173]
  calc ∫ b, (val (𝔟.v892529 q ⊓ y.step b) - if b ≤ 0 then val (𝔟.v892529 q) else 0)
      ≤ ∫ b, ((val ((Z.w692982 𝔟).v892529 p ⊓ (Z.w420401 y).step b) -
          if b ≤ 0 then val ((Z.w692982 𝔟).v892529 p) else 0) + (Set.Ioo b₀ b₁).indicator (fun _ => ε) b) :=
        MeasureTheory.integral_mono hf (hg.add hi) w167635
    _ = _ := by
        rw [MeasureTheory.integral_add hg hi, MeasureTheory.integral_indicator_const _ measurableSet_Ioo]
        simp [MeasureTheory.Measure.real, smul_eq_mul]

theorem w230224 {k : ℕ} (D : w904492.v999155 M k) {p : w637941 P × w637941 P} (hp : p ≠ 0) {y : M.F}
    (hy : (Set.range y.step).Finite) : ∑ v, w530770 (D.z v) y ≤ w530770 (Z.w520393 D.v565840 p) (Z.w420401 y) := by
  have : Infinite 𝔽 := CharZero.infinite 𝔽
  obtain ⟨b₀, b₁, hb₀, hb₁⟩ := w280740 hy
  obtain ⟨a₀, ha₀⟩ := D.v565840.low
  obtain ⟨a₁, ha₁⟩ := D.v565840.high
  have htop : ∀ a ≤ a₀, D.v565840.step a = w657597.const ⊤ := fun a ha =>
    le_antisymm (w657597.w859788 _) (ha₀ ▸ D.v565840.anti ha)
  have hbot : ∀ a, a₁ ≤ a → D.v565840.step a = w657597.const ⊥ := fun a ha =>
    le_antisymm (ha₁ ▸ D.v565840.anti ha) (w657597.w995346 _)
  set w702044 := (MeasureTheory.volume (Set.Ioo b₀ b₁)).toReal
  set w490593 := (MeasureTheory.volume (Set.Ioo a₀ a₁)).toReal
  have w930635 : 0 ≤ w490593 := ENNReal.toReal_nonneg
  have w594884 : 0 ≤ w702044 := ENNReal.toReal_nonneg
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set ε := δ / (w490593 * w702044 + 1)
  have hε : 0 < ε := div_pos hδ (by positivity)
  have w000881 : ∀ᶠ s : OnePoint 𝔽 in Filter.cofinite, ∀ 𝔟 ∈ Set.range D.v565840.step, ∀ U ∈ Set.range y.step,
      w322504.w553964 (M := M) (𝔟.v892529 (w904492.v749107 s) ⊓ U) ≤ (𝔟.v467638 (w657597.const U)).v857391 + ε := by
    rw [Filter.eventually_all_finite D.v565840.fin]
    rintro 𝔟 ⟨a, rfl⟩
    rw [Filter.eventually_all_finite hy]
    intro U _
    have ht := w657597.v691101 (D.v565840.deg a) (w657597.w079396 U).1
    simp only [w657597.w166962] at ht
    exact ht.eventually (ge_mem_nhds (lt_add_of_pos_right _ hε))
  have : Infinite (OnePoint 𝔽) := Infinite.of_injective _ OnePoint.coe_injective
  obtain ⟨s, hs⟩ := w000881.exists
  have hps := w946187 s
  have w850081 : (Z.w420401 y).v463997 = y.v463997 := (Z.w194888 y).1
  have hf := w560912.w047084.w527455 (D.v565840.v892529 (w904492.v749107 s)) y
  have hg := w560912.w047084.w527455 (Z.w520393 D.v565840 p) (Z.w420401 y)
  have hi : MeasureTheory.Integrable ((Set.Ioo a₀ a₁).indicator fun _ => w702044 * ε) :=
    (MeasureTheory.integrable_indicator_iff measurableSet_Ioo).2 (MeasureTheory.integrableOn_const (by simp))
  have w167635 : ∀ a, (w530770 (w560912.v777704 ((D.v565840.v892529 (w904492.v749107 s)).step a)) y - if a ≤ 0 then y.v463997 else 0) ≤
      (w530770 (w560912.v777704 ((Z.w520393 D.v565840 p).step a)) (Z.w420401 y) - if a ≤ 0 then (Z.w420401 y).v463997 else 0) +
        (Set.Ioo a₀ a₁).indicator (fun _ => w702044 * ε) a := by
    intro a
    have hr : (Z.w520393 D.v565840 p).step a = (Z.w692982 (D.v565840.step a)).v892529 p := w711124 _ p a
    rw [w711124, hr, w850081]
    by_cases hlo : a ≤ a₀
    · have hnot : a ∉ Set.Ioo a₀ a₁ := fun ha => (not_lt.2 hlo) ha.1
      rw [htop a hlo, w657597.w166962, Z.w074322, Z.w771813, w657597.w166962, Set.indicator_of_notMem hnot,
        w560912.w047084.w259590, w560912.w047084.w259590, w850081]
      simp
    · by_cases hhi : a₁ ≤ a
      · have hnot : a ∉ Set.Ioo a₀ a₁ := fun ha => (not_lt.2 hhi) ha.2
        rw [hbot a hhi, w657597.w166962, Z.w074322, Z.w516836, w657597.w166962, Set.indicator_of_notMem hnot,
          w560912.w390320, w560912.w390320, w468558, w468558]
        simp
      · push Not at hlo hhi
        rw [Set.indicator_of_mem (show a ∈ Set.Ioo a₀ a₁ from ⟨hlo, hhi⟩)]
        have := Z.w961822 (D.v565840.deg a) hps hp hb₀ hb₁ (hs _ ⟨a, rfl⟩)
        linarith
  have w137697 : w530770 (D.v565840.v892529 (w904492.v749107 s)) y ≤ w530770 (Z.w520393 D.v565840 p) (Z.w420401 y) + w490593 * (w702044 * ε) := by
    rw [w560912.w047084.w447700, w560912.w047084.w447700 (Z.w520393 D.v565840 p)]
    calc _ ≤ ∫ a, ((w530770 (w560912.v777704 ((Z.w520393 D.v565840 p).step a)) (Z.w420401 y) -
            if a ≤ 0 then (Z.w420401 y).v463997 else 0) + (Set.Ioo a₀ a₁).indicator (fun _ => w702044 * ε) a) :=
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

theorem w330547 {k : ℕ} (D : w904492.v999155 M k) {p : w637941 P × w637941 P} (hp : p ≠ 0) (y : M.F) :
    ∑ v, w530770 (D.z v) y ≤ w530770 (Z.w520393 D.v565840 p) (Z.w420401 y) := by
  have w418967 : LipschitzWith 1 Z.w420401 :=
    LipschitzWith.of_dist_le_mul fun y z => by simpa using Z.w429674 y z
  have hL : Continuous fun y : M.F => ∑ v, w530770 (D.z v) y :=
    continuous_finsetSum _ fun v _ => (w881953 (D.z v)).continuous
  have hR : Continuous fun y : M.F => w530770 (Z.w520393 D.v565840 p) (Z.w420401 y) :=
    (w881953 _).continuous.comp w418967.continuous
  have hC := isClosed_le hL hR
  have hsub : {y : M.F | (Set.range y.step).Finite} ⊆
      {y : M.F | ∑ v, w530770 (D.z v) y ≤ w530770 (Z.w520393 D.v565840 p) (Z.w420401 y)} :=
    fun y hy => Z.w230224 D hp hy
  have w264725 := (w560912.w524577.mono hsub).closure_eq
  rw [hC.closure_eq] at w264725
  have hy : y ∈ {y : M.F | ∑ v, w530770 (D.z v) y ≤ w530770 (Z.w520393 D.v565840 p) (Z.w420401 y)} := by
    rw [w264725]; exact Set.mem_univ y
  exact hy

end w507421

end w883580.Field
