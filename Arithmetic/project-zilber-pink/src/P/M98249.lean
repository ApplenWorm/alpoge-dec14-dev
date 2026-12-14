module
public import P.M06871

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone.w307353.w526436
open w357961 w357961.w080701 w357961.w560388 w903466 v767560
open w883580.Cone.w954366

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {a c : ℕ → ℝ → ℝ≥0}

def w586089 (n : ℕ) (r : ℝ≥0) (a : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => a i μ - w398937 n (fun _ : ℝ => r) i μ

theorem w253548 (n : ℕ) (r : ℝ≥0) : w849085 n (w398937 n (fun _ : ℝ => r)) := by
  refine ⟨fun i => ?_, ⟨r, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold w398937; split_ifs
    · exact measurable_const
    · exact measurable_const
  · unfold w398937; split_ifs
    · exact le_rfl
    · exact zero_le
  · unfold w398937; split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le | omega
  · unfold w398937; rw [if_neg (by omega)]

theorem w198711 {r : ℝ≥0} {i : ℕ} (hi : i < n) (μ : ℝ) : w398937 n (fun _ : ℝ => r) i μ = r := by
  simp only [w398937, if_pos hi]

theorem w644008 (ha : w849085 n a) (r : ℝ≥0) : w849085 n (w586089 n r a) := by
  have hβ := w253548 n r
  obtain ⟨B, hB⟩ := ha.2.1
  refine ⟨fun i => (ha.1 i).sub (hβ.1 i), ⟨B, fun i μ => tsub_le_self.trans (hB i μ)⟩, fun i μ => ?_,
    fun i hi => ?_⟩
  · unfold w586089
    by_cases h : i + 1 < n
    · rw [w198711 h, w198711 (by omega)]
      exact tsub_le_tsub_right (ha.2.2.1 i μ) r
    · rw [ha.2.2.2 (i + 1) (by omega), Pi.zero_apply, zero_tsub]
      exact zero_le
  · funext μ
    simp [w586089, ha.2.2.2 i hi]

theorem w443759 (ha : w849085 n a) {r : ℝ≥0} (hra : ∀ μ ∈ v383305 p, r ≤ a (n - 1) μ) (i : ℕ) :
    ∀ μ ∈ v383305 p, a i μ = (w398937 n (fun _ : ℝ => r) + w586089 n r a) i μ := by
  intro μ hμ
  have hanti : Antitone fun k => a k μ := antitone_nat_of_succ_le fun k => ha.2.2.1 k μ
  show a i μ = w398937 n (fun _ : ℝ => r) i μ + (a i μ - w398937 n (fun _ : ℝ => r) i μ)
  rw [add_tsub_cancel_of_le]
  by_cases h : i < n
  · rw [w198711 h]
    exact (hra μ hμ).trans (hanti (by omega : i ≤ n - 1))
  · simp only [w398937, if_neg h, Pi.zero_apply]
    exact zero_le

theorem w623051 (hW : w356041) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ v383305 p) :
    w485894 p (w868153 U) :=
  ⟨measurable_real_toNNReal.indicator hU, ⟨p, by rintro _ ⟨μ, -, rfl⟩; exact w159508 hW hUI μ⟩⟩

theorem w589730 (hW : w356041) {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {B B' : ℝ≥0}
    (hfB : ∀ μ, f μ ≤ B) (hgB : ∀ μ, g μ ≤ B') {γ : ℝ → ℝ≥0} (hγ : w485894 p γ) :
    w025060 p (w883580.v036057 p (f + g)) γ = w025060 p (w883580.v036057 p f) γ + w025060 p (w883580.v036057 p g) γ := by
  have h : w883580.v036057 p (f + g) = w883580.v036057 p f + w883580.v036057 p g := by
    funext μ
    by_cases hμ : μ ∈ v383305 p
    · simp [w883580.v036057, Set.indicator_of_mem hμ]
    · simp [w883580.v036057, Set.indicator_of_notMem hμ]
  rw [h, w714753 (w883580.v036057 p f + w883580.v036057 p g) γ, w298957 (w724504 hW hf hfB) (w724504 hW hg hgB) hγ,
    w714753 γ (w883580.v036057 p f), w714753 γ (w883580.v036057 p g)]

theorem w591058 (hW : w356041) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ v383305 p) (ha : w849085 n a)
    (hc : w849085 n c) (m i : ℕ) :
    w025060 p (w883580.v036057 p ((a + c) i)) (w883580.v036057 p (w398937 m (w868153 U) i)) +
            (if i = m then w025060 p (w883580.v036057 p (c i)) (w868153 U) else 0) =
      w025060 p (w883580.v036057 p (a i)) (w883580.v036057 p (w398937 m (w868153 U) i)) +
        w025060 p (w883580.v036057 p (c i)) (w883580.v036057 p (w398937 (m + 1) (w868153 U) i)) := by
  have hγ := w623051 hW hU hUI
  have hcg : w883580.v036057 p (w868153 U) = w868153 U := by simpa using w994027 hUI (1 : ℝ≥0)
  obtain ⟨w672824, w674354⟩ := ha.2.1
  obtain ⟨w708367, hBc⟩ := hc.2.1
  rcases lt_trichotomy i m with h | h | h
  · rw [show w398937 m (w868153 U) i = w868153 U by simp [w398937, h],
      show w398937 (m + 1) (w868153 U) i = w868153 U by simp [w398937, show i < m + 1 by omega], hcg, if_neg h.ne,
      add_zero, Pi.add_apply]
    exact w589730 hW (ha.1 i) (hc.1 i) (w674354 i) (hBc i) hγ
  · subst h
    rw [show w398937 i (w868153 U) i = 0 by simp [w398937], show w398937 (i + 1) (w868153 U) i = w868153 U by simp [w398937],
      if_pos rfl, hcg, w214466]
    simp only [w620427, zero_add]
  · rw [show w398937 m (w868153 U) i = 0 by simp [w398937, show ¬ i < m by omega],
      show w398937 (m + 1) (w868153 U) i = 0 by simp [w398937, show ¬ i < m + 1 by omega], if_neg h.ne', w214466]
    simp only [w620427, add_zero]

theorem w857740 (hW : w356041) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ v383305 p)
    (ha : w849085 n a) (hc : w849085 n c) {m : ℕ} (hm : m < n) :
    v376252 p n (a + c) (w398937 m (w868153 U)) + w025060 p (w883580.v036057 p (c m)) (w868153 U) =
      v376252 p n a (w398937 m (w868153 U)) + v376252 p n c (w398937 (m + 1) (w868153 U)) := by
  have h := Finset.sum_congr rfl fun i (_ : i ∈ Finset.range n) => w591058 hW hU hUI ha hc m i
  simp only [Finset.sum_add_distrib] at h
  rw [Finset.sum_ite_eq' (Finset.range n) m, if_pos (Finset.mem_range.2 hm)] at h
  unfold v376252
  exact h

theorem w341459 (hW : w356041) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ v383305 p) (ha : w849085 n a)
    (hc : w849085 n c) {m : ℕ} (hm : m < n) {r : ℝ≥0} (hra : ∀ μ ∈ v383305 p, r ≤ a (n - 1) μ)
    (w652731 : ∀ μ ∈ U, c m μ + r ≤ a m μ) (i : ℕ) :
    w025060 p (w883580.v036057 p ((a + c) i)) (w883580.v036057 p (w398937 m (w868153 U) i)) +
            (if i = m then w025060 p (w883580.v036057 p (c i)) (w868153 U) else 0) =
      (if i < m then w025060 p (w883580.v036057 p (fun _ : ℝ => r)) (w868153 U) else 0) +
        (w025060 p (w883580.v036057 p ((w586089 n r a + c) i)) (w883580.v036057 p (w398937 m (w868153 U) i)) +
          w025060 p (w883580.v036057 p (w586089 n r a i ⊓ c i))
            (w883580.v036057 p (w398937 (m + 1) (w868153 U) i - w398937 m (w868153 U) i))) := by
  have hγ := w623051 hW hU hUI
  have hcg : w883580.v036057 p (w868153 U) = w868153 U := by simpa using w994027 hUI (1 : ℝ≥0)
  have ha' := w644008 ha r
  obtain ⟨w672824, w674354⟩ := ha'.2.1
  obtain ⟨w708367, hBc⟩ := hc.2.1
  rcases lt_trichotomy i m with h | h | h
  · have w660186 : i < n := by omega
    rw [show w398937 m (w868153 U) i = w868153 U by simp [w398937, h],
      show w398937 (m + 1) (w868153 U) i = w868153 U by simp [w398937, show i < m + 1 by omega], tsub_self, w214466,
      if_neg h.ne, if_pos h]
    simp only [w620427,         hcg, add_zero]
    have hsum : w883580.v036057 p ((a + c) i) = w883580.v036057 p ((fun _ : ℝ => r) + (w586089 n r a + c) i) := by
      funext μ
      by_cases hμ : μ ∈ v383305 p
      · simp only [w883580.v036057, Set.indicator_of_mem hμ, Pi.add_apply]
        rw [w443759             ha hra i μ hμ]
        simp only [Pi.add_apply, w198711 w660186, add_assoc]
      · simp [w883580.v036057, Set.indicator_of_notMem hμ]
    rw [hsum]
    exact w589730 hW measurable_const ((ha'.1 i).add (hc.1 i)) (fun _ => le_rfl) (B' := w672824 + w708367)
      (fun μ => add_le_add (w674354 i μ) (hBc i μ)) hγ
  · subst h
    rw [show w398937 i (w868153 U) i = 0 by simp [w398937], show w398937 (i + 1) (w868153 U) i = w868153 U by simp [w398937],
      tsub_zero, if_pos rfl, if_neg (lt_irrefl i), hcg, w214466]
    simp only [w620427, zero_add]
    unfold w025060
    congr 1
    funext μ
    by_cases hμU : μ ∈ U
    · have hμ := hUI hμU
      have hle : c i μ ≤ w586089 n r a i μ := by
        unfold w586089
        rw [w198711 hm]
        exact le_tsub_of_add_le_right (w652731 μ hμU)
      simp only [w883580.v036057, Set.indicator_of_mem hμ, Pi.inf_apply]
      rw [inf_eq_right.2 hle]
    · simp [w868153, Set.indicator_of_notMem hμU]
  · rw [show w398937 m (w868153 U) i = 0 by simp [w398937, show ¬ i < m by omega],
      show w398937 (m + 1) (w868153 U) i = 0 by simp [w398937, show ¬ i < m + 1 by omega], if_neg h.ne',
      if_neg (by omega : ¬ i < m), tsub_self, w214466]
    simp only [w620427, add_zero]

theorem w305638 (hW : w356041) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ v383305 p)
    (ha : w849085 n a) (hc : w849085 n c) {m : ℕ} (hm : m < n) {r : ℝ≥0} (hra : ∀ μ ∈ v383305 p, r ≤ a (n - 1) μ)
    (w652731 : ∀ μ ∈ U, c m μ + r ≤ a m μ) :
    v376252 p n (a + c) (w398937 m (w868153 U)) + w025060 p (w883580.v036057 p (c m)) (w868153 U) =
      m * w025060 p (w883580.v036057 p (fun _ : ℝ => r)) (w868153 U) +
        (v376252 p n (w586089 n r a + c) (w398937 m (w868153 U)) +
          ∑ i ∈ Finset.range n, w025060 p (w883580.v036057 p (w586089 n r a i ⊓ c i))
            (w883580.v036057 p (w398937 (m + 1) (w868153 U) i - w398937 m (w868153 U) i))) := by
  have h := Finset.sum_congr rfl fun i (_ : i ∈ Finset.range n) => w341459 hW hU hUI ha hc hm hra w652731 i
  have hs : ∑ i ∈ Finset.range n, (if i < m then w025060 p (w883580.v036057 p (fun _ : ℝ => r)) (w868153 U) else 0) =
      m * w025060 p (w883580.v036057 p (fun _ : ℝ => r)) (w868153 U) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have : (Finset.range n).filter (fun i => i < m) = Finset.range m := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [this, Finset.card_range]
  simp only [Finset.sum_add_distrib] at h
  rw [Finset.sum_ite_eq' (Finset.range n) m, if_pos (Finset.mem_range.2 hm), hs] at h
  unfold v376252
  exact h

end w883580.Cone.w307353.w526436
