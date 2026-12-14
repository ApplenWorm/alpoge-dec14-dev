module
public import P.M04439
public import P.M90746
public import P.M77223
public import P.M14974

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.w835475
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492 w883580.Cone

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : w131897 → ZMod (p ^ n)}

theorem w098730 (U : Set ℝ) (t : ℝ≥0) (j i : ℕ) (μ : ℝ) :
    (t • w398937 j (w868153 U)) i μ = if i < j then t * w868153 U μ else 0 := by
  unfold w398937
  by_cases h : i < j <;> simp [h]

theorem w899128 {U : Set ℝ} (hU : MeasurableSet U) (t : ℝ≥0) (j i : ℕ) :
    Measurable ((t • w398937 j (w868153 U)) i) := by
  have hg : Measurable (w868153 U) := measurable_real_toNNReal.indicator hU
  unfold w398937
  by_cases h : i < j
  · simp [h, hg.const_smul]
  · rw [Pi.smul_apply, if_neg h, _root_.smul_zero]
    exact measurable_zero

theorem w008136 {a f : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (hf : ∀ i, Measurable (f i))
    (w554030 : ∀ i μ, a (i + 1) μ - f (i + 1) μ ≤ a i μ - f i μ) : w849085 n (a - f) := by
  obtain ⟨hm, ⟨B, hB⟩, -, hz⟩ := ha
  refine ⟨fun i => (hm i).sub (hf i), ⟨B, fun i μ => tsub_le_self.trans (hB i μ)⟩, w554030, fun i hi => ?_⟩
  funext μ
  simp [hz i hi]

theorem w876814 {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ v383305 p) {m : ℕ} (hm : m < n)
    {a c : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (hc : w849085 n c)
    (hac : ∀ i, ∀ μ ∈ v383305 p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) {ω : ℝ≥0}
    (hω : ∀ μ ∈ U, a m μ - c m μ = ω * μ.toNNReal) :
    w849085 n (a - min ω 1 • w398937 (m + 1) (w868153 U)) ∧ w849085 n (c - min ω 1 • w398937 m (w868153 U)) ∧
      (∀ i, ∀ μ ∈ v383305 p, (c - min ω 1 • w398937 m (w868153 U)) i μ ≤ (a - min ω 1 • w398937 (m + 1) (w868153 U)) i μ) ∧
      min ω 1 • w398937 (m + 1) (w868153 U) + (a - min ω 1 • w398937 (m + 1) (w868153 U)) = a ∧
      min ω 1 • w398937 m (w868153 U) + (c - min ω 1 • w398937 m (w868153 U)) = c := by
  set θ := min ω 1 with hθ
  have w580022 : θ ≤ ω := min_le_left _ _
  have hanti : ∀ μ {i j : ℕ}, i ≤ j → a j μ ≤ a i μ := fun μ i j h =>
    antitone_nat_of_succ_le (f := fun k => a k μ) (fun k => ha.2.2.1 k μ) h
  have w152636 : ∀ μ, μ ∉ U → w868153 U μ = 0 := fun μ hμ => Set.indicator_of_notMem hμ _
  have key : ∀ μ ∈ U, c m μ + θ * w868153 U μ ≤ a m μ := by
    intro μ hμ
    have hca := (hac m μ (hUI hμ)).1
    have h1 : θ * w868153 U μ ≤ a m μ - c m μ := by
      rw [hω μ hμ, w868153, Set.indicator_of_mem hμ]
      exact mul_le_mul_of_nonneg_right w580022 zero_le
    calc c m μ + θ * w868153 U μ ≤ c m μ + (a m μ - c m μ) := add_le_add le_rfl h1
      _ = a m μ := add_tsub_cancel_of_le hca
  have w047094 : ∀ i, ∀ μ ∈ U, i ≤ m → θ * w868153 U μ ≤ a i μ := fun i μ hμ hi =>
    (le_add_self.trans (key μ hμ)).trans (hanti μ hi)
  have w103763 : ∀ i, ∀ μ ∈ U, i < m → θ * w868153 U μ ≤ c i μ := fun i μ hμ hi =>
    (w047094 (i + 1) μ hμ hi).trans ((hac i μ (hUI hμ)).2)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine w008136 ha (fun i => w899128 hU _ _ i)
      (fun i μ => ?_)
    rw [w098730, w098730]
    by_cases hμ : μ ∈ U
    · split_ifs with h1 h2 h2
      · exact tsub_le_tsub_right (ha.2.2.1 i μ) _
      · exact absurd (by omega) h2
      · obtain rfl : i = m := by omega
        rw [tsub_zero]
        exact le_tsub_of_add_le_right ((add_le_add (hac i μ (hUI hμ)).2 le_rfl).trans (key μ hμ))
      · rw [tsub_zero, tsub_zero]
        exact ha.2.2.1 i μ
    · rw [w152636 μ hμ, mul_zero, ite_self, ite_self, tsub_zero, tsub_zero]
      exact ha.2.2.1 i μ
  · refine w008136 hc (fun i => w899128 hU _ _ i)
      (fun i μ => ?_)
    rw [w098730, w098730]
    by_cases hμ : μ ∈ U
    · split_ifs with h1 h2 h2
      · exact tsub_le_tsub_right (hc.2.2.1 i μ) _
      · exact absurd (by omega) h2
      · obtain rfl : m = i + 1 := by omega
        rw [tsub_zero]
        exact le_tsub_of_add_le_right ((key μ hμ).trans (hac i μ (hUI hμ)).2)
      · rw [tsub_zero, tsub_zero]
        exact hc.2.2.1 i μ
    · rw [w152636 μ hμ, mul_zero, ite_self, ite_self, tsub_zero, tsub_zero]
      exact hc.2.2.1 i μ
  · intro i μ w743437
    simp only [Pi.sub_apply]
    rw [w098730, w098730]
    by_cases hμ : μ ∈ U
    · split_ifs with h1 h2 h2
      · exact tsub_le_tsub_right (hac i μ w743437).1 _
      · exact absurd (by omega) h2
      · obtain rfl : i = m := by omega
        rw [tsub_zero]
        exact le_tsub_of_add_le_right (key μ hμ)
      · rw [tsub_zero, tsub_zero]
        exact (hac i μ w743437).1
    · rw [w152636 μ hμ, mul_zero, ite_self, ite_self, tsub_zero, tsub_zero]
      exact (hac i μ w743437).1
  · funext i μ
    simp only [Pi.add_apply, Pi.sub_apply]
    refine add_tsub_cancel_of_le ?_
    rw [w098730]
    split_ifs with hi
    · by_cases hμ : μ ∈ U
      · exact w047094 i μ hμ (by omega)
      · rw [w152636 μ hμ, mul_zero]
        exact zero_le
    · exact zero_le
  · funext i μ
    simp only [Pi.add_apply, Pi.sub_apply]
    refine add_tsub_cancel_of_le ?_
    rw [w098730]
    split_ifs with hi
    · by_cases hμ : μ ∈ U
      · exact w103763 i μ hμ hi
      · rw [w152636 μ hμ, mul_zero]
        exact zero_le
    · exact zero_le

theorem w003943 : MeasurableSet (v383305 p) :=
  (measurable_indicator_const_iff (1 : ℝ≥0)).1 (w925589 (p := p)).1.1

theorem w714753 (f g : ℝ → ℝ≥0) : w025060 p f g = w025060 p g f := by
  unfold w025060
  congr 1
  funext μ
  ring

theorem w054942 (f g : ℝ → ℝ≥0) (t : ℝ≥0) : w025060 p f (t • g) = t * w025060 p f g := by
  unfold w025060
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem w245290 {f : ℝ → ℝ≥0} (hf : Measurable f) (hb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B) :
    w485894 p (w883580.v036057 p f) := by
  obtain ⟨B, hB⟩ := hb
  refine ⟨hf.indicator w003943, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  by_cases hμ : μ ∈ v383305 p
  · simp [w883580.v036057, Set.indicator_of_mem hμ, hB μ]
  · simp [w883580.v036057, Set.indicator_of_notMem hμ]

theorem w943921 {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ v383305 p) : w485894 p (w868153 U) := by
  obtain ⟨hm, hb⟩ := w643795.w935520 hU hUI
  exact ⟨hm, ⟨p, by rintro _ ⟨μ, -, rfl⟩; exact hb μ⟩⟩

theorem w021470 {ι : Type} (s : Finset ι) {f : ι → ℝ → ℝ≥0} (hf : ∀ i, w485894 p (f i)) :
    w485894 p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact w485894.const (p := p) 0
  | insert j s hj ih => rw [Finset.sum_insert hj]; exact (hf j).add ih

theorem w822238 {ι : Type} {δ : ℝ → ℝ≥0} (hδ : w485894 p δ) (s : Finset ι) {f : ι → ℝ → ℝ≥0}
    (hf : ∀ i, w485894 p (f i)) : w025060 p δ (∑ i ∈ s, f i) = ∑ i ∈ s, w025060 p δ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w025060]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, w298957 (hf j) (w021470 s hf) hδ, ih]

theorem w853247 {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ v383305 p) {j : ℕ} (hj : j ≤ n)
    {t : ℝ≥0} (ht : t ≤ 1) : w849085 n (t • w398937 j (w868153 U)) := by
  refine w643795.w253841 hU hUI (fun i => if i < j then t else 0) (fun i => ?_) (fun i => ?_) (fun i => ?_)
    (fun i hi => ?_)
  · rw [Pi.smul_apply]
    unfold w398937
    split_ifs <;> simp
  · split_ifs <;> simp [ht]
  · split_ifs <;> first | exact le_rfl | exact zero_le | omega
  · rw [if_neg (by omega)]

theorem w033023 {U : Set ℝ} (hUI : U ⊆ v383305 p) {m : ℕ} (hm : m < n) (f : ℕ → ℝ → ℝ≥0) (x₁ : ℝ≥0)
    {g : ℕ → ℝ → ℝ≥0} (hg : ∀ i, g i = (if i < m then 1 else if i = m then x₁ else 0 : ℝ≥0) • w868153 U) :
    v376252 p n f g = ∑ i ∈ Finset.range m, w025060 p (w883580.v036057 p (f i)) (w868153 U) + x₁ * w025060 p (w883580.v036057 p (f m)) (w868153 U) := by
  unfold v376252
  have hP : ∀ i, w025060 p (w883580.v036057 p (f i)) (w883580.v036057 p (g i)) =
      ((if i < m then 1 else if i = m then x₁ else 0 : ℝ≥0) : ℝ) * w025060 p (w883580.v036057 p (f i)) (w868153 U) := by
    intro i
    rw [hg i, w643795.w221163, w643795.w533796 hUI, w054942]
  have hsplit : ∀ i ∈ Finset.range n, w025060 p (w883580.v036057 p (f i)) (w883580.v036057 p (g i)) =
      (if i < m then w025060 p (w883580.v036057 p (f i)) (w868153 U) else 0) +
        (if i = m then x₁ * w025060 p (w883580.v036057 p (f i)) (w868153 U) else 0) := by
    intro i _
    rw [hP i]
    rcases lt_trichotomy i m with h | h | h
    · simp [h, h.ne]
    · subst h; simp
    · simp [not_lt.2 h.le, h.ne']
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range n) m,
    if_pos (Finset.mem_range.2 hm), ← Finset.sum_filter]
  congr 2
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem w067475 {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ v383305 p) {f f' : ℝ → ℝ≥0}
    (hf' : Measurable f') (hb : ∃ B : ℝ≥0, ∀ μ, f' μ ≤ B) (t : ℝ≥0) (h : f = t • w868153 U + f') :
    w025060 p (w883580.v036057 p f) (w868153 U) = w025060 p (w883580.v036057 p f') (w868153 U) + t * w025060 p (w868153 U) (w868153 U) := by
  have hc : w883580.v036057 p f = t • w868153 U + w883580.v036057 p f' := by
    rw [h]
    funext μ
    by_cases hμ : μ ∈ v383305 p
    · simp [w883580.v036057, Set.indicator_of_mem hμ]
    · have hμU : μ ∉ U := fun h' => hμ (hUI h')
      simp [w883580.v036057, Set.indicator_of_notMem hμ, w868153, hμU]
  have hγ := w943921 hU hUI
  have hγ' : w485894 p (t • w868153 U) := ⟨hγ.1.const_smul t, by
    obtain ⟨B, hB⟩ := hγ.2
    refine ⟨t * B, ?_⟩
    rintro _ ⟨μ, hμ, rfl⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB ⟨μ, hμ, rfl⟩) zero_le⟩
  rw [hc, w714753, w298957 hγ' (w245290 hf' hb) hγ, w054942, w714753 (w868153 U) (w883580.v036057 p f')]
  ring

theorem w344510 {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) {E : w131897 → ZMod (p ^ n)} (hE : w369767 E) :
    v050344 E (w255659 S n a E) := by
  have h := (w761562 S ha le_rfl hE).1
  have hr : v040221 p n ∘ E = E := by
    funext ω
    simp [v040221]
  rwa [hr] at h

theorem w464318 {a c : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (hc : w849085 n c) (hE : w369767 (v908891 E₁ E₂))
    (v : OnePoint (ZMod p)) : w521195 (w372404 S n a c E₁ E₂ v) ∧ v050344 (v908891 E₁ E₂) (w372404 S n a c E₁ E₂ v) := by
  have hl := (w418397 (p := p) hE v).1
  refine ⟨v362312.w797064 (w005909 S ha) (w005909 S hc) hl,
    w849039.w005887 ((w344510 S ha hl.v206528).mono ?_) ((w344510 S hc hl.snd).mono ?_)⟩
  · intro ω ω' h
    simp only [v908891, Prod.mk.injEq] at h
    cases v with
    | infty => simp [w339665, h.2]
    | coe s => simp [w339665, h.1, h.2]
  · intro ω ω' h
    simp only [v908891, Prod.mk.injEq] at h
    cases v with
    | infty => simp [w734374, h.1]
    | coe s => simp [w734374, h.2]

theorem w332791 {a c : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (hc : w849085 n c) (t : ℝ≥0)
    (hE : w369767 (v908891 E₁ E₂)) (v : OnePoint (ZMod p)) :
    w372404 S n (t • a) (t • c) E₁ E₂ v = t • w372404 S n a c E₁ E₂ v := by
  obtain ⟨hL, -, -⟩ := w418397 (p := p) hE v
  unfold w372404 w501155
  rw [w524991 S ha t hL.v206528, w524991 S hc t hL.snd, w903466.w658576]

end w883580.w835475
