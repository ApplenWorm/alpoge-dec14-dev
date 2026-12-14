module
public import P.M14013
public import P.M01722

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492

variable {p : ℕ} [Fact p.Prime]

theorem w150995 (hW : w356041) {μ : ℝ} (h : μ ∈ v383305 p) : 1 < μ ∧ μ < p := by
  rw [hW.1 p] at h
  exact h

theorem w791429 (hW : w356041) {U : Set ℝ} (hUI : U ⊆ v383305 p) (μ : ℝ) : w868153 U μ ≤ (p : ℝ≥0) := by
  unfold w868153
  by_cases hμ : μ ∈ U
  · rw [Set.indicator_of_mem hμ]
    have := (w150995 hW (hUI hμ)).2
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith [(w150995 hW (hUI hμ)).1])]
    exact_mod_cast this.le
  · rw [Set.indicator_of_notMem hμ]
    exact zero_le

theorem w986958 {U : Set ℝ} (hU : MeasurableSet U) : Measurable (w868153 U) :=
  measurable_real_toNNReal.indicator hU

private theorem w362916 {n j : ℕ} (hj : j ≤ n) {γ : ℝ → ℝ≥0} (hγ : Measurable γ) {B : ℝ≥0} (hB : ∀ μ, γ μ ≤ B) :
    w849085 n (w398937 j γ) := by
  refine ⟨fun m => ?_, ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold w398937; split_ifs
    · exact hγ
    · exact measurable_const
  · unfold w398937; split_ifs
    · exact hB μ
    · exact zero_le
  · unfold w398937; split_ifs with h1 h2 h2
    · exact le_rfl
    · omega
    · exact zero_le
    · exact le_rfl
  · unfold w398937; funext μ; simp [show ¬ m < j by omega]

theorem w496636 (hW : w356041) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ v383305 p) {n m : ℕ}
    (hm : m < n) (ε : ℝ≥0) (hε : ε ≤ 1) : w849085 n (w287704 U m ε) ∧ w849085 n (w352953 U m ε) := by
  have hg := w986958 hU
  have hb := w791429 hW hUI
  constructor
  · refine ⟨fun i => ?_, ⟨p, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
    · unfold w287704; split_ifs
      · exact hg
      · exact hg.const_smul _
      · exact measurable_const
    · unfold w287704; split_ifs
      · exact hb μ
      · simp only [Pi.smul_apply, smul_eq_mul]
        exact (mul_le_of_le_one_left zero_le tsub_le_self).trans (hb μ)
      · exact zero_le
    · unfold w287704; split_ifs <;> (try simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]) <;> first | omega | exact le_rfl | exact zero_le |
        exact mul_le_of_le_one_left zero_le tsub_le_self
    · unfold w287704; funext μ; simp [show ¬ i < m by omega, show i ≠ m by omega]
  · refine ⟨fun i => ?_, ⟨p, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
    · unfold w352953; split_ifs
      · exact hg
      · exact hg.const_smul _
      · exact measurable_const
    · unfold w352953; split_ifs
      · exact hb μ
      · simp only [Pi.smul_apply, smul_eq_mul]
        exact (mul_le_of_le_one_left zero_le hε).trans (hb μ)
      · exact zero_le
    · unfold w352953; split_ifs <;> (try simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]) <;> first | omega | exact le_rfl | exact zero_le |
        exact mul_le_of_le_one_left zero_le hε
    · unfold w352953; funext μ; simp [show ¬ i < m by omega, show i ≠ m by omega]

theorem w530749 {γ : ℝ → ℝ≥0} (h : ∀ μ ∉ v383305 p, γ μ = 0) : w883580.v036057 p γ = γ := by
  funext μ
  unfold w883580.v036057
  by_cases hμ : μ ∈ v383305 p
  · rw [Set.indicator_of_mem hμ]
  · rw [Set.indicator_of_notMem hμ, h μ hμ]

theorem w660117 {U : Set ℝ} {μ : ℝ} (h : μ ∉ U) : w868153 U μ = 0 := by
  unfold w868153
  exact Set.indicator_of_notMem h _

theorem w201096 (γ : ℝ → ℝ≥0) (c : ℝ≥0) : w025060 p (c • γ) (c • γ) = (c : ℝ) ^ 2 * w025060 p γ γ := by
  unfold w025060
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem w982145 : w025060 p 0 0 = 0 := by
  unfold w025060
  simp

theorem w998725 {n m : ℕ} (hm : m < n) (A B : ℝ) :
    ∑ i ∈ Finset.range n, (if i < m then A else if i = m then B else 0) = m * A + B := by
  obtain ⟨r, rfl⟩ : ∃ r, n = m + 1 + r := ⟨n - (m + 1), by omega⟩
  rw [Finset.sum_range_add, Finset.sum_range_succ]
  have h1 : ∑ x ∈ Finset.range m, (if x < m then A else if x = m then B else 0) = m * A := by
    rw [Finset.sum_congr rfl fun x hx => if_pos (Finset.mem_range.mp hx)]
    simp
  have h2 : ∑ x ∈ Finset.range r, (if m + 1 + x < m then A else if m + 1 + x = m then B else 0) = 0 :=
    Finset.sum_eq_zero fun x _ => by rw [if_neg (by omega), if_neg (by omega)]
  rw [h1, h2, if_neg (lt_irrefl m), if_pos rfl]
  ring

variable {U : Set ℝ} {m : ℕ} {ε : ℝ≥0}

theorem w967245 (hUI : U ⊆ v383305 p) (i : ℕ) :
    w025060 p (w883580.v036057 p (w287704 U m ε i)) (w883580.v036057 p (w287704 U m ε i)) =
      (if i < m then 1 else if i = m then ((1 - ε : ℝ≥0) : ℝ) ^ 2 else 0) * w025060 p (w868153 U) (w868153 U) := by
  have w573381 : ∀ μ ∉ v383305 p, w287704 U m ε i μ = 0 := fun μ hμ => by
    have : μ ∉ U := fun h => hμ (hUI h)
    unfold w287704; split_ifs <;> simp [w660117 this]
  rw [w530749 w573381]
  unfold w287704
  split_ifs
  · ring
  · rw [w201096]
  · rw [w982145]; ring

theorem w049502 (hUI : U ⊆ v383305 p) (i : ℕ) :
    w025060 p (w883580.v036057 p (w352953 U m ε i)) (w883580.v036057 p (w352953 U m ε i)) =
      (if i < m then 1 else if i = m then (ε : ℝ) ^ 2 else 0) * w025060 p (w868153 U) (w868153 U) := by
  have w573381 : ∀ μ ∉ v383305 p, w352953 U m ε i μ = 0 := fun μ hμ => by
    have : μ ∉ U := fun h => hμ (hUI h)
    unfold w352953; split_ifs <;> simp [w660117 this]
  rw [w530749 w573381]
  unfold w352953
  split_ifs
  · ring
  · rw [w201096]
  · rw [w982145]; ring

theorem w325717 (hε : ε ≤ 1 - ε) (i : ℕ) (μ : ℝ) : w352953 U m ε i μ ≤ w287704 U m ε i μ := by
  unfold w352953 w287704
  split_ifs
  · exact le_rfl
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_left hε _
  · exact le_rfl

variable {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ} {N : Finset (OnePoint (ZMod p))}
  {E₁ E₂ : w131897 → ZMod (p ^ n)}

theorem w278054 (hW : w356041) (hU : MeasurableSet U) (hUI : U ⊆ v383305 p) (hm : m < n)
    (hε : ε ≤ 1 - ε) (hE : w369767 (v908891 E₁ E₂)) (k : ℝ≥0) (s : OnePoint (ZMod p)) :
    w225675 (k • w372404 S n (w287704 U m ε) (w352953 U m ε) E₁ E₂ s) ^ 2 =
      (k : ℝ) ^ 2 * ((2 * m + ((1 - ε : ℝ≥0) : ℝ) ^ 2 + (ε : ℝ) ^ 2) * w025060 p (w868153 U) (w868153 U)) := by
  have w316566 : ε ≤ 1 := hε.trans tsub_le_self
  obtain ⟨hb, he⟩ := w496636 hW hU hUI hm ε w316566
  have hle : ∀ i, ∀ μ ∈ v383305 p, w352953 U m ε i μ ≤ w287704 U m ε i μ := fun i μ _ => w325717 hε i μ
  rw [w889675, mul_pow, ← w206583, w877101 S hb hb he he hle hle hE s]
  unfold v376252
  simp_rw [w967245 hUI, w049502 hUI]
  rw [← Finset.sum_mul, ← Finset.sum_mul, w998725 hm, w998725 hm]
  ring

theorem w689512 (N : Finset (OnePoint (ZMod p))) : w322081 N (fun _ => 0) = 0 :=
  le_antisymm ((w442408 N _).trans (by simp)) zero_le

theorem w467327 (hW : w356041) (hUI : U ⊆ v383305 p) (hk : 3 ≤ N.card) (i : ℕ) {μ : ℝ} (hμ : μ ∈ v383305 p) :
    (1 / 2) * (∑ _v ∈ N, ((w398937 (m + 1) (w868153 U) i μ : ℝ) + (w398937 m (w868153 U) i μ : ℝ))) ^ 2 +
      (1 / 2) * (w975879 N ((fun _ => w398937 (m + 1) (w868153 U)) - fun _ => w398937 m (w868153 U)) i μ : ℝ) ^ 2 =
    (if i < m then 2 * (N.card : ℝ) ^ 2 else if i = m then ((N.card : ℝ) ^ 2 + ((N.card : ℝ) - 2) ^ 2) / 2 else 0) *
      (w868153 U μ : ℝ) ^ 2 := by
  have hμ1 := (w150995 hW hμ).1
  simp only [Finset.sum_const, nsmul_eq_mul]
  unfold w975879 w398937
  simp only [Pi.sub_apply]
  by_cases hU : μ ∈ U
  · have hg : w868153 U μ = μ.toNNReal := by unfold w868153; exact Set.indicator_of_mem hU _
    have hpos : 0 < μ.toNNReal := Real.toNNReal_pos.mpr (by linarith)
    rcases lt_trichotomy i m with h | h |     h
    · rw [if_pos (by omega), if_pos h, if_pos h, tsub_self]
      simp only [zero_div, w689512, mul_zero, NNReal.coe_zero]
      push_cast; ring
    · subst h
      rw [if_pos (by omega), if_neg (lt_irrefl i), if_neg (lt_irrefl i), if_pos rfl]
      simp only [Pi.zero_apply, tsub_zero,    NNReal.coe_zero, add_zero]
      rw [hg, div_self hpos.ne']
      have hds := (w864151 (N :=              N) (ω := 1) (by push_cast; linarith [show (3 : ℝ) ≤ N.card by exact_mod_cast hk]) le_rfl).1
      simp only [w964486] at hds
      push_cast at hds ⊢
      rw [hds]
      have : ((μ.toNNReal : ℝ)) = μ := Real.coe_toNNReal _ (by linarith)
      rw [this]
      ring
    · simp only [show ¬ i < m + 1 by omega,   show ¬ i < m by omega, show i ≠ m by omega, if_false]
      simp [w689512]
  · have hg : w868153 U μ = 0 := w660117 hU
    split_ifs <;> simp [hg, w689512]

private theorem w920586 (hW : w356041) : MeasurableSet (v383305 p) := by
  rw [hW.1 p]
  exact measurableSet_Ioo

theorem w161665 (hW : w356041) (hU : MeasurableSet U) (hUI : U ⊆ v383305 p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : w369767 (v908891 E₁ E₂)) (s : OnePoint (ZMod p)) :
    w225675 (v812354 p N (fun v => w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂ v) s) ^ 2 ≤
      (m * (2 * (N.card : ℝ) ^ 2) + ((N.card : ℝ) ^ 2 + ((N.card : ℝ) - 2) ^ 2) / 2) * w025060 p (w868153 U) (w868153 U) := by
  have hb : w849085 n (w398937 (m + 1) (w868153 U)) := w362916 hm (w986958 hU) (w791429 hW hUI)
  have he : w849085 n (w398937 m (w868153 U)) := w362916 hm.le (w986958 hU) (w791429 hW hUI)
  have hca : ∀ (_v : OnePoint (ZMod p)) i, ∀ μ ∈ v383305 p, w398937 m (w868153 U) i μ ≤ w398937 (m + 1) (w868153 U) i μ := by
    intro _ i μ _
    unfold w398937
    split_ifs <;> first | exact le_rfl | exact zero_le | omega
  have key := w942401 S (N := N) (a := fun _ => w398937 (m + 1) (w868153 U)) (c := fun _ => w398937 m (w868153 U))
    (fun _ => hb) (fun _ => he) hca hE (Z := fun _ : w131897 => ()) (v724198.w873154 hE.1) (y := fun _ => 0)
    (fun _ _ => fun g _ => w834850 g) s
  have w743437 := w920586 (p := p) hW
  have hint : ∀ i, ∫ μ in v383305 p, ((1 / 2) * (∑ _v ∈ N, ((w398937 (m + 1) (w868153 U) i μ : ℝ) + (w398937 m (w868153 U) i μ : ℝ))) ^ 2 +
      (1 / 2) * (w975879 N ((fun _ => w398937 (m + 1) (w868153 U)) - fun _ => w398937 m (w868153 U)) i μ : ℝ) ^ 2) ∂w099946 p =
      (if i < m then 2 * (N.card : ℝ) ^ 2 else if i = m then ((N.card : ℝ) ^ 2 + ((N.card : ℝ) - 2) ^ 2) / 2 else 0) *
        w025060 p (w868153 U) (w868153 U) := by
    intro i
    rw [setIntegral_congr_fun w743437 fun μ hμ => w467327 hW hUI hk i hμ, integral_const_mul]
    congr 1
    unfold w025060
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun μ hμ => by
      rw [w660117 fun h => hμ (hUI h)]; simp]
    congr 1
    funext μ
    ring
  calc w225675 (v812354 p N (fun v => w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂ v) s) ^ 2
      = w225675 (v812354 p N (fun v => w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂ v ⊞₂
          (fun _ => (0 : W.M.F)) v) s) ^ 2 := by simp only [w360789]
    _ ≤ _ := key
    _ = _ := by
      simp only [w714229.w971349]
      rw [Finset.sum_congr rfl fun i _ => hint i, ← Finset.sum_mul, w998725 hm]
      unfold w225675
      simp

end w883580.Cone
