module
public import P.M04298
public import P.M94598
public import P.M91076
public import P.M73033
public import P.M49789
public import P.M25480

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone.w954366
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : w131897 → ZMod (p ^ n)} {a c : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}

omit [W.IsDense] in
theorem w159508 (hW : w356041) {U : Set ℝ} (hUI : U ⊆ v383305 p) (μ : ℝ) : w868153 U μ ≤ p := by
  by_cases hμ : μ ∈ U
  · have h := hUI hμ
    rw [hW.1 p] at h
    simp only [w868153, Set.indicator_of_mem hμ]
    rw [Real.toNNReal_le_iff_le_coe]
    simpa using h.2.le
  · simp [w868153, Set.indicator_of_notMem hμ]

omit [W.IsDense] in
theorem w145082 (hW : w356041) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ v383305 p) {j : ℕ}
    (hj : j ≤ n) : w849085 n (w398937 j (w868153 U)) := by
  refine ⟨fun i => ?_, ⟨p, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold w398937; split_ifs
    · exact measurable_real_toNNReal.indicator hU
    · exact measurable_const
  · unfold w398937; split_ifs
    · exact w159508 hW hUI μ
    · exact zero_le
  · unfold w398937; split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le | omega
  · unfold w398937; rw [if_neg (by omega)]

omit [W.IsDense] in
theorem w883773 (hW : w356041) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ v383305 p) {m : ℕ} (hm : m < n)
    (ha : w849085 n a) (hac : ∀ i, ∀ μ ∈ v383305 p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ)
    (w236188 : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ) :
    w849085 n (fun i μ => a i μ - θ * w398937 (m + 1) (w868153 U) i μ) := by
  have hb := w145082 (n := n) hW hU hUI (j := m + 1) (by omega)
  obtain ⟨B, hB⟩ := ha.2.1
  refine ⟨fun i => (ha.1 i).sub (measurable_const.mul (hb.1 i)), ⟨B, fun i μ => tsub_le_self.trans (hB i μ)⟩,
    fun i μ => ?_, fun i hi => ?_⟩
  · simp only [w398937]
    by_cases hμ : μ ∈ U
    · have hg : w868153 U μ = μ.toNNReal := Set.indicator_of_mem hμ _
      by_cases h1 : i + 1 < m + 1
      · rw [if_pos h1, if_pos (by omega : i < m + 1)]
        exact tsub_le_tsub_right (ha.2.2.1 i μ) _
      · by_cases h2 : i < m + 1
        · have w588651 : i = m := by omega
          subst w588651
          rw [if_neg h1, if_pos h2,   Pi.zero_apply, mul_zero, tsub_zero, hg]
          exact (hac i μ (hUI hμ)).2.trans
            (le_tsub_of_add_le_left   ((le_tsub_iff_right (hac i μ (hUI hμ)).1).mp (w236188 μ hμ)))
        · rw [if_neg h1, if_neg h2]
          simp only [Pi.zero_apply, mul_zero, tsub_zero]
          exact ha.2.2.1 i μ
    · have hg : w868153 U μ = 0 := Set.indicator_of_notMem hμ _
      split_ifs <;> simp only [hg, Pi.zero_apply, mul_zero, tsub_zero] <;> exact ha.2.2.1 i μ
  · funext μ
    simp [ha.2.2.2 i hi]

omit [W.IsDense] in
theorem w514389 (hW : w356041) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ v383305 p) {m : ℕ} (hm : m < n)
    (hc : w849085 n c) (hac : ∀ i, ∀ μ ∈ v383305 p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ)
    (w236188 : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ) :
    w849085 n (fun i μ => c i μ - θ * w398937 m (w868153 U) i μ) := by
  have hb := w145082 (n := n) hW hU hUI (j := m) (by omega)
  obtain ⟨B, hB⟩ := hc.2.1
  refine ⟨fun i => (hc.1 i).sub (measurable_const.mul (hb.1 i)), ⟨B, fun i μ => tsub_le_self.trans (hB i μ)⟩,
    fun i μ => ?_, fun i hi => ?_⟩
  · simp only [w398937]
    by_cases hμ : μ ∈ U
    · have hg : w868153 U μ = μ.toNNReal := Set.indicator_of_mem hμ _
      by_cases h1 : i + 1 < m
      · rw [if_pos h1, if_pos (by omega : i < m)]
        exact tsub_le_tsub_right (hc.2.2.1 i μ) _
      · by_cases h2 : i < m
        · have w588651 : i + 1 = m := by omega
          rw [if_neg h1, if_pos h2, Pi.zero_apply, mul_zero, tsub_zero, hg]
          have h3 := (hac m μ (hUI hμ)).1
          have h4 := (hac i μ (hUI hμ)).2
          rw [w588651] at h4
          have h5 : c m μ ≤ a m μ - θ     * μ.toNNReal :=
            le_tsub_of_add_le_left ((le_tsub_iff_right h3).mp (w236188 μ hμ))
          rw [w588651]
          exact h5.trans (tsub_le_tsub_right h4 _)
        · rw [if_neg h1, if_neg h2]
          simp only [Pi.zero_apply, mul_zero, tsub_zero]
          exact hc.2.2.1 i μ
    · have hg : w868153 U μ = 0 := Set.indicator_of_notMem hμ _
      split_ifs <;> simp only [hg, Pi.zero_apply, mul_zero, tsub_zero] <;> exact hc.2.2.1 i μ
  · funext μ
    simp [hc.2.2.2 i hi]

omit [W.IsDense] in
theorem w994027 {U : Set ℝ} (hUI : U ⊆ v383305 p) (t : ℝ≥0) : w883580.v036057 p (t • w868153 U) = t • w868153 U := by
  funext μ
  by_cases hμ : μ ∈ v383305 p
  · simp [w883580.v036057, Set.indicator_of_mem hμ]
  · have hμU : μ ∉ U := fun h => hμ (hUI h)
    simp [w883580.v036057, Set.indicator_of_notMem hμ, w868153, Set.indicator_of_notMem hμU]

omit [W.IsDense] in
theorem w453103 {U : Set ℝ} (hUI : U ⊆ v383305 p) (t t' : ℝ≥0) :
    w629832 p (w883580.v036057 p (t • w868153 U)) (w883580.v036057 p (t' • w868153 U)) = ((t : ℝ) - t') ^ 2 * w025060 p (w868153 U) (w868153 U) := by
  rw [w994027 hUI, w994027 hUI]
  unfold w629832 w025060
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

omit [W.IsDense] in
theorem w192012 {U : Set ℝ} (hUI : U ⊆ v383305 p) {m : ℕ} (hm : m < n) {ε : ℝ≥0} (hε : ε ≤ 1) :
    w521941 p n (w287704 U m ε) (w398937 (m + 1) (w868153 U)) = (ε : ℝ) ^ 2 * w025060 p (w868153 U) (w868153 U) := by
  unfold w521941
  rw [Finset.sum_eq_single m]
  · have h1 : w287704 U m ε m = (1 - ε) • w868153 U := by simp [w287704]
    have h2 : w398937 (m + 1) (w868153 U) m = (1 : ℝ≥0) •  w868153 U := by simp [w398937]
    rw [h1, h2, w453103 hUI, NNReal.coe_sub hε]
    push_cast
    ring
  · intro i _ hi
    have h : w287704 U m ε i = w398937 (m + 1) (w868153 U) i := by
      simp only [w287704, w398937]
      split_ifs <;> first | rfl | omega
    rw [h]
    unfold w629832
    simp
  · intro h
    exact absurd (Finset.mem_range.mpr hm) h

omit [W.IsDense] in
theorem w978057 {U : Set ℝ} (hUI : U ⊆ v383305 p) {m : ℕ} (hm : m < n) (ε : ℝ≥0) :
    w521941 p n (w352953 U m ε) (w398937 m (w868153 U)) = (ε : ℝ) ^ 2 * w025060 p (w868153 U) (w868153 U) := by
  unfold w521941
  rw [Finset.sum_eq_single m]
  · have h1 : w352953 U m ε m = ε • w868153 U := by simp [w352953]
    have h2 : w398937 m (w868153 U) m = (0 : ℝ≥0) •  w868153 U := by simp [w398937]
    rw [h1, h2, w453103 hUI]
    push_cast
    ring
  · intro i _ hi
    have h : w352953 U m ε i = w398937 m (w868153 U) i := by
      simp only [w352953, w398937]
      split_ifs <;> first | rfl | omega
    rw [h]
    unfold w629832
    simp
  · intro h
    exact absurd (Finset.mem_range.mpr hm) h

omit [W.IsDense] in
theorem w913061 (hW : w356041) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ v383305 p) {m : ℕ}
    (hm : m < n) (ε : ℝ≥0) : w849085 n (w287704 U m ε) := by
  have hg : Measurable (w868153 U) := measurable_real_toNNReal.indicator hU
  have hle : ∀ μ, (1 - ε) * w868153 U μ ≤ w868153 U μ := fun μ =>
    (mul_le_mul_of_nonneg_right tsub_le_self zero_le).trans_eq (one_mul _)
  refine ⟨fun i => ?_, ⟨p, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold w287704; split_ifs
    · exact hg
    · exact hg.const_smul _
    · exact measurable_const
  · unfold w287704; split_ifs
    · exact w159508 hW hUI μ
    · exact (hle μ).trans (w159508 hW hUI μ)
    · exact zero_le
  · unfold w287704
    split_ifs <;> (try simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]) <;>
      first | exact le_rfl | exact zero_le | exact hle μ | omega
  · unfold w287704; rw [if_neg (by omega), if_neg (by omega)]

omit [W.IsDense] in
theorem w280586 (hW : w356041) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ v383305 p) {m : ℕ}
    (hm : m < n) {ε : ℝ≥0} (hε : ε ≤ 1) : w849085 n (w352953 U m ε) := by
  have hg : Measurable (w868153 U) := measurable_real_toNNReal.indicator hU
  have hle : ∀ μ, ε * w868153 U μ ≤ w868153 U μ := fun μ =>
    (mul_le_mul_of_nonneg_right hε zero_le).trans_eq (one_mul _)
  refine ⟨fun i => ?_, ⟨p, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold w352953; split_ifs
    · exact hg
    · exact hg.const_smul _
    · exact measurable_const
  · unfold w352953; split_ifs
    · exact w159508 hW hUI μ
    · exact (hle μ).trans (w159508 hW hUI μ)
    · exact zero_le
  · unfold w352953
    split_ifs <;> (try simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]) <;>
      first | exact le_rfl | exact zero_le | exact hle μ | omega
  · unfold w352953; rw [if_neg (by omega), if_neg (by omega)]

omit [W.IsDense] in
theorem w724504 (hW : w356041) {f : ℝ → ℝ≥0} (hf : Measurable f) {B : ℝ≥0} (hB : ∀ μ, f μ ≤ B) :
    w485894 p (w883580.v036057 p f) := by
  have w743437 : MeasurableSet (v383305 p) := by rw [hW.1 p]; exact measurableSet_Ioo
  refine ⟨hf.indicator w743437, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  by_cases hμ : μ ∈ v383305 p
  · simp only [w883580.v036057, Set.indicator_of_mem hμ]; exact hB μ
  · simp only [w883580.v036057, Set.indicator_of_notMem hμ]; exact zero_le

omit [W.IsDense] in
theorem w505267 (f g : ℝ → ℝ≥0) (t : ℝ≥0) : w025060 p f (t • g) = t * w025060 p f g := by
  unfold w025060
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

omit [W.IsDense] in
theorem w620427 (f : ℝ → ℝ≥0) : w025060 p f 0 = 0 := by
  unfold w025060; simp

omit [W.IsDense] in
theorem w214466 : w883580.v036057 p 0 = 0 := by
  funext μ; simp [w883580.v036057]

omit [W.IsDense] in
theorem w714753 (f g : ℝ → ℝ≥0) : w025060 p f g = w025060 p g f := by
  unfold w025060; congr 1; funext μ; ring

omit [W.IsDense] in
theorem w922256 (hW : w356041) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ v383305 p) {m : ℕ} (hm : m < n)
    (ha : w849085 n a) (hc : w849085 n c) (hac : ∀ i, ∀ μ ∈ v383305 p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ)
    (w236188 : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ) (i : ℕ) :
    w025060 p (w883580.v036057 p ((fun μ => a i μ - θ * w398937 (m + 1) (w868153 U) i μ) + fun μ => c i μ - θ * w398937 m (w868153 U) i μ))
            (w883580.v036057 p (w398937 m (w868153 U) i)) +
      w025060 p (w883580.v036057 p ((fun μ => a i μ - θ * w398937 (m + 1) (w868153 U) i μ) ⊓ fun μ => c i μ - θ * w398937 m (w868153 U) i μ))
        (w883580.v036057 p (w398937 (m + 1) (w868153 U) i - w398937 m (w868153 U) i)) =
      w025060 p (w883580.v036057 p (a i)) (w883580.v036057 p (w398937 m (w868153 U) i)) + w025060 p (w883580.v036057 p (c i)) (w883580.v036057 p (w398937 (m + 1) (w868153 U) i)) -
        (if i < m then 2 * θ * w025060 p (w868153 U) (w868153 U) else 0) := by
  classical
  have hcg : w883580.v036057 p (w868153 U) = w868153 U := by simpa using w994027 hUI (1 : ℝ≥0)
  have hg0 : ∀ μ, μ ∉ U → w868153 U μ = 0 := fun μ h => Set.indicator_of_notMem h _
  have hgU : ∀ μ, μ ∈ U → w868153 U μ = μ.toNNReal := fun μ h => Set.indicator_of_mem h _
  have hanti : ∀ μ, Antitone fun k => a k μ := fun μ => antitone_nat_of_succ_le fun k => ha.2.2.1 k μ
  have w241438 : w485894 p (w868153 U) := ⟨measurable_real_toNNReal.indicator hU, ⟨p, by rintro _ ⟨μ, -, rfl⟩; exact w159508 hW hUI μ⟩⟩
  obtain ⟨w672824, w674354⟩ := ha.2.1
  obtain ⟨w708367, hBc⟩ := hc.2.1
  rcases lt_trichotomy i m with h | h | h
  · have he : w398937 m (w868153 U) i = w868153 U := by simp [w398937, h]
    have hb : w398937 (m + 1) (w868153 U) i = w868153 U := by simp [w398937, show i < m + 1 by omega]
    rw [he, hb, tsub_self, w214466, w620427,             add_zero, if_pos h, hcg]
    rw [w714753 _ (w868153 U), w714753 _ (w868153 U),    w714753 _ (w868153 U)]
    have hsum : w883580.v036057 p (a i) + w883580.v036057 p (c i) =
        w883580.v036057 p ((fun μ => a i μ - θ * w868153 U μ) + fun μ => c i μ - θ * w868153 U μ) + (2 * θ) • w868153 U := by
      funext μ
      by_cases hμ : μ ∈ v383305 p
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, w883580.v036057, Set.indicator_of_mem hμ]
        have h1 : θ * w868153 U μ ≤ a i μ := by
          by_cases hμU : μ ∈ U
          · rw [hgU μ hμU]; exact (w236188 μ hμU).trans  (tsub_le_self.trans (hanti μ (by omega)))
          · rw [hg0 μ hμU, mul_zero]; exact zero_le
        have h2 : θ * w868153 U μ ≤ c i μ := by
          by_cases hμU : μ ∈ U
          · rw [hgU μ hμU]
            exact (w236188 μ hμU).trans (tsub_le_self.trans ((hanti μ (by omega : i + 1 ≤ m)).trans (hac i μ hμ).2))
          · rw [hg0 μ hμU, mul_zero]; exact zero_le
        rw [two_mul, add_mul, add_add_add_comm, tsub_add_cancel_of_le h1, tsub_add_cancel_of_le h2]
      · have hμU : μ ∉ U := fun h' => hμ (hUI h')
        simp [w883580.v036057, Set.indicator_of_notMem hμ, hg0 μ hμU]
    have hca : w485894 p (w883580.v036057 p (a i)) := w724504 hW (ha.1 i) (w674354 i)
    have hcc : w485894 p (w883580.v036057 p (c i)) := w724504 hW (hc.1 i) (hBc i)
    have hX : w485894 p (w883580.v036057 p ((fun μ => a i μ - θ * w868153 U μ) + fun μ => c i μ - θ * w868153 U μ)) :=
      w724504 hW (((ha.1 i).sub (measurable_const.mul    w241438.1)).add ((hc.1 i).sub (measurable_const.mul w241438.1)))
        (B := w672824 + w708367) fun μ => add_le_add (tsub_le_self.trans (w674354 i μ)) (tsub_le_self.trans (hBc i μ))
    have e1 := w298957 hca hcc w241438
    rw [hsum, w298957 hX (w241438.smul _) w241438, w505267] at e1
    push_cast at e1
    linarith
  · subst h
    have he : w398937 i (w868153 U) i = 0 := by simp [w398937]
    have hb : w398937 (i + 1) (w868153 U) i = w868153 U := by simp [w398937]
    rw [he, hb, tsub_zero, w214466, w620427, w620427, zero_add, zero_add, if_neg (lt_irrefl i),
      sub_zero, hcg]
    congr 1
    funext μ
    by_cases hμ : μ ∈ v383305 p
    · simp only [Pi.inf_apply, Pi.zero_apply, mul_zero, tsub_zero, w883580.v036057, Set.indicator_of_mem hμ]
      apply min_eq_right
      by_cases hμU : μ ∈ U
      · rw [hgU μ hμU]
        exact le_tsub_of_add_le_left ((le_tsub_iff_right (hac i μ hμ).1).mp (w236188 μ hμU))
      · rw [hg0 μ hμU, mul_zero, tsub_zero]; exact (hac i μ hμ).1
    · simp [w883580.v036057, Set.indicator_of_notMem hμ]
  · have he : w398937 m (w868153 U) i = 0 := by simp [w398937, show ¬ i < m by omega]
    have hb : w398937 (m + 1) (w868153 U) i = 0 := by simp [w398937, show ¬ i < m + 1 by omega]
    rw [he, hb, if_neg (by omega)]
    simp [w214466, w620427]

end w883580.Cone.w954366
