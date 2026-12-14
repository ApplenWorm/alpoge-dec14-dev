module
public import P.M51629
public import P.M59085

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

def w818276 (p : ℕ) (γ : ℝ → ℝ≥0) : Prop :=
  Measurable γ ∧ (∃ B : ℝ≥0, ∀ μ, γ μ ≤ B) ∧ ∀ μ ∉ v383305 p, γ μ = 0

theorem w818276.add {γ γ' : ℝ → ℝ≥0} (h : w818276 p γ) (h' : w818276 p γ') : w818276 p (γ + γ') := by
  obtain ⟨hm, ⟨B, hB⟩, w573381⟩ := h
  obtain ⟨hm', ⟨B', hB'⟩, hv'⟩ := h'
  refine ⟨hm.add hm', ⟨B + B', fun μ => add_le_add (hB μ) (hB' μ)⟩, fun μ hμ => ?_⟩
  simp [w573381 μ hμ, hv' μ hμ]

theorem w818276.v078602 {ι : Type} {t : Finset ι} {γ : ι → ℝ → ℝ≥0} (h : ∀ i ∈ t, w818276 p (γ i)) :
    w818276 p (∑ i ∈ t, γ i) := by
  classical
  revert h
  refine Finset.induction_on t (fun _ => ?_) (fun a s ha ih h => ?_)
  · refine ⟨?_, ⟨0, fun μ => ?_⟩, fun μ _ => ?_⟩
    · simp only [Finset.sum_empty]
      exact measurable_const
    · simp
    · simp
  · rw [Finset.sum_insert ha]
    exact w818276.add (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem w818276.v121055 {γ γ' : ℝ → ℝ≥0} (h : w818276 p γ) (h' : Measurable γ') : w818276 p (γ - γ') := by
  obtain ⟨hm, ⟨B, hB⟩, w573381⟩ := h
  refine ⟨hm.sub h', ⟨B, fun μ => (tsub_le_self).trans (hB μ)⟩, fun μ hμ => ?_⟩
  simp [w573381 μ hμ]

theorem w894523 (hW : w356041) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ v383305 p) :
    w818276 p (w868153 U) := by
  exact ⟨w986958 hU, ⟨p, w791429 hW hUI⟩, fun μ hμ => w660117 fun h => hμ (hUI h)⟩

theorem w029823 {η l : ℝ} (w054873 : w247121 η l ⊆ v383305 p) : w818276 p ((lo η l).toNNReal • w609296 η l) := by
  have hA := w516697 w054873
  have h1 : ∀ μ, w609296 η l μ ≤ 1 := fun μ => by
    unfold w609296
    by_cases hμ : μ ∈ w247121 η l
    · simp [Set.indicator_of_mem hμ]
    · simp [Set.indicator_of_notMem hμ]
  refine ⟨hA.1.1.const_smul _, ⟨(lo η l).toNNReal, fun μ => ?_⟩, fun μ hμ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_of_le_one_right zero_le (h1 μ)
  · simp [hA.2 μ hμ]

variable {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ} {E₁ E₂ : w131897 → ZMod (p ^ n)} {m : ℕ}

private def w870789 (m : ℕ) (d : ℝ≥0) (γ : ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i => if i < m then γ else if i = m then d • γ else 0

private theorem w848115 {γ : ℝ → ℝ≥0} (hγ : w818276 p γ) {n m : ℕ} (hm : m < n) {d : ℝ≥0} (hd : d ≤ 1) :
    w849085 n (w870789 m d γ) := by
  obtain ⟨hg, ⟨B, hB⟩, -⟩ := hγ
  refine ⟨fun i => ?_, ⟨B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold w870789; split_ifs
    · exact hg
    · exact hg.const_smul _
    · exact measurable_const
  · unfold w870789; split_ifs
    · exact hB μ
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact (mul_le_of_le_one_left zero_le hd).trans (hB μ)
    · exact zero_le
  · unfold w870789; split_ifs <;> (try simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]) <;>
      first | omega | exact le_rfl | exact zero_le | exact mul_le_of_le_one_left zero_le hd
  · unfold w870789; funext μ; simp [show ¬ i < m by omega, show i ≠ m by omega]

private theorem w936336 (m : ℕ) (d : ℝ≥0) (γ γ' : ℝ → ℝ≥0) :
    w870789 m d (γ + γ') = w870789 m d γ + w870789 m d γ' := by
  funext i
  simp only [Pi.add_apply]
  unfold w870789
  split_ifs <;> simp [smul_add]

private theorem w096126 (m : ℕ) (d : ℝ≥0) : w870789 m d 0 = 0 := by
  funext i
  unfold w870789
  split_ifs <;> simp

private theorem w797792 {m : ℕ} {γ : ℝ → ℝ≥0} {d d' : ℝ≥0} (h : d ≤ d') (i : ℕ) (μ : ℝ) :
    w870789 m d γ i μ ≤ w870789 m d' γ i μ := by
  unfold w870789
  split_ifs
  · exact le_rfl
  · simp only [Pi.smul_apply, smul_eq_mul]
    gcongr
  · exact le_rfl

private theorem w565392 {m : ℕ} {γ : ℝ → ℝ≥0} {c d : ℝ≥0} (hcd : c + d = 1) :
    c • w398937 m γ + d • w398937 (m + 1) γ = w870789 m d γ := by
  funext i
  simp only [Pi.add_apply, Pi.smul_apply]
  unfold w398937 w870789
  split_ifs <;> first | omega | rw [← add_smul, hcd, one_smul] | simp

private theorem w427432 (m : ℕ) (γ : ℝ → ℝ≥0) : w398937 (m + 1) γ = w870789 m 1 γ := by
  funext i
  unfold w398937 w870789
  split_ifs <;> first | omega | simp

private theorem w005062 (m : ℕ) (γ : ℝ → ℝ≥0) : w398937 m γ = w870789 m 0 γ := by
  funext i
  unfold w398937 w870789
  split_ifs <;> first | omega | simp

private theorem w519404 (c d : ℝ≥0) (γ γ' : ℝ → ℝ≥0) :
    w025060 p (c • γ) (d • γ') = (c : ℝ) * d * w025060 p γ γ' := by
  unfold w025060
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

private theorem w807705 (c : ℝ≥0) (γ γ' : ℝ → ℝ≥0) :
    w629832 p (c • γ) (c • γ') = (c : ℝ) ^ 2 * w629832 p γ γ' := by
  unfold w629832
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

private theorem w072203 : w629832 p 0 0 = 0 := by
  unfold w629832
  simp

private theorem w804123 (γ γ' : ℝ → ℝ≥0) : 0 ≤ w025060 p γ γ' :=
  integral_nonneg fun μ => by positivity

private theorem w440773 {m : ℕ} {d : ℝ≥0} {γ : ℝ → ℝ≥0} (h : ∀ μ ∉ v383305 p, γ μ = 0) (i : ℕ) :
    ∀ μ ∉ v383305 p, w870789 m d γ i μ = 0 := fun μ hμ => by
  unfold w870789
  split_ifs <;> simp [h μ hμ]

private theorem w852676 {n m : ℕ} {γ γ' : ℝ → ℝ≥0} (hγ : w818276 p γ) (hγ' : w818276 p γ') (hm : m < n)
    (d d' : ℝ≥0) : v376252 p n (w870789 m d γ) (w870789 m d' γ') = ((m : ℝ) + (d : ℝ) * d') * w025060 p γ γ' := by
  unfold v376252
  have hi : ∀ i, w025060 p (w883580.v036057 p (w870789 m d γ i)) (w883580.v036057 p (w870789 m d' γ' i)) =
      (if i < m then 1 else if i = m then (d : ℝ) * d' else 0) * w025060 p γ γ' := fun i => by
    rw [w530749 (w440773 hγ.2.2 i), w530749 (w440773 hγ'.2.2 i)]
    unfold w870789
    split_ifs
    · ring
    · rw [w519404]
    · rw [w982145]; ring
  simp_rw [hi]
  rw [← Finset.sum_mul, w998725 hm]
  ring

private theorem w900466 {n m : ℕ} {γ γ' : ℝ → ℝ≥0} (hγ : w818276 p γ) (hγ' : w818276 p γ') (hm : m < n)
    (d : ℝ≥0) : w521941 p n (w870789 m d γ) (w870789 m d γ') = ((m : ℝ) + (d : ℝ) ^ 2) * w629832 p γ γ' := by
  unfold w521941
  have hi : ∀ i, w629832 p (w883580.v036057 p (w870789 m d γ i)) (w883580.v036057 p (w870789 m d γ' i)) =
      (if i < m then 1 else if i = m then (d : ℝ) ^ 2 else 0) * w629832 p γ γ' := fun i => by
    rw [w530749 (w440773 hγ.2.2 i), w530749 (w440773 hγ'.2.2 i)]
    unfold w870789
    split_ifs
    · ring
    · rw [w807705]
    · rw [w072203]; ring
  simp_rw [hi]
  rw [← Finset.sum_mul, w998725 hm]
  ring

def w118096 (S : w911996 D) (n m : ℕ) (γ : ℝ → ℝ≥0) (E₁ E₂ : w131897 → ZMod (p ^ n)) (v : OnePoint (ZMod p)) : W.M.F :=
  w372404 S n (w398937 (m + 1) γ) (w398937 m γ) E₁ E₂ v

def w662844 (S : w911996 D) (n m : ℕ) (ε : ℝ≥0) (γ : ℝ → ℝ≥0) (E₁ E₂ : w131897 → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    W.M.F :=
  w372404 S n (ε • w398937 m γ + (1 - ε) • w398937 (m + 1) γ) ((1 - ε) • w398937 m γ + ε • w398937 (m + 1) γ) E₁ E₂ v

private theorem w197391 (γ : ℝ → ℝ≥0) (v : OnePoint (ZMod p)) :
    w118096 S n m γ E₁ E₂ v = w372404 S n (w870789 m 1 γ) (w870789 m 0 γ) E₁ E₂ v := by
  unfold w118096
  rw [w427432, w005062]

private theorem w299230 {ε : ℝ≥0} (hε : ε ≤ 1) (γ : ℝ → ℝ≥0) (v : OnePoint (ZMod p)) :
    w662844 S n m ε γ E₁ E₂ v = w372404 S n (w870789 m (1 - ε) γ) (w870789 m ε γ) E₁ E₂ v := by
  unfold w662844
  rw [w565392 (add_tsub_cancel_of_le hε), w565392 (tsub_add_cancel_of_le hε)]

private theorem w115828 (hE : w369767 (v908891 E₁ E₂)) (v : OnePoint (ZMod p)) : w372404 S n 0 0 E₁ E₂ v = 0 := by
  obtain ⟨hL, -, -⟩ := w418397 (p := p) hE v
  unfold w372404 w501155
  rw [w549911 S hL.v206528, w549911 S hL.snd, w360789]

theorem w054696 (U : Set ℝ) {ε : ℝ≥0} (hε : ε ≤ 1) (v : OnePoint (ZMod p)) :
    w372404 S n (w287704 U m ε) (w352953 U m ε) E₁ E₂ v = w662844 S n m ε (w868153 U) E₁ E₂ v := by
  rw [w299230 S hε]
  rfl

theorem w962149 {γ γ' : ℝ → ℝ≥0} (hγ : w818276 p γ) (hγ' : w818276 p γ') (hm : m < n)
    (hE : w369767 (v908891 E₁ E₂)) (v : OnePoint (ZMod p)) :
    w118096 S n m (γ + γ') E₁ E₂ v = w118096 S n m γ E₁ E₂ v ⊞₂ w118096 S n m γ' E₁ E₂ v := by
  rw [w197391, w197391, w197391, w936336, w936336]
  exact w532463 S (w848115 hγ hm le_rfl) (w848115 hγ' hm le_rfl) (w848115 hγ hm zero_le)
    (w848115 hγ' hm zero_le) hE v

theorem w417696 {γ γ' : ℝ → ℝ≥0} (hγ : w818276 p γ) (hγ' : w818276 p γ') (hm : m < n) {ε : ℝ≥0}
    (hε : ε ≤ 1) (hE : w369767 (v908891 E₁ E₂)) (v : OnePoint (ZMod p)) :
    w662844 S n m ε (γ + γ') E₁ E₂ v = w662844 S n m ε γ E₁ E₂ v ⊞₂ w662844 S n m ε γ' E₁ E₂ v := by
  rw [w299230 S hε, w299230 S hε, w299230 S hε, w936336, w936336]
  exact w532463 S (w848115 hγ hm tsub_le_self) (w848115 hγ' hm tsub_le_self) (w848115 hγ hm hε)
    (w848115 hγ' hm hε) hE v

theorem w073905 {γ γ' : ℝ → ℝ≥0} (hγ : w818276 p γ) (hγ' : w818276 p γ') (hm : m < n) {ε : ℝ≥0}
    (hε : ε ≤ 1 - ε) (hE : w369767 (v908891 E₁ E₂)) (v : OnePoint (ZMod p)) :
    w530770 (w662844 S n m ε γ E₁ E₂ v) (w662844 S n m ε γ' E₁ E₂ v) =
      (2 * m + ((1 - ε : ℝ≥0) : ℝ) ^ 2 + (ε : ℝ) ^ 2) * w025060 p γ γ' := by
  have w316566 : ε ≤ 1 := hε.trans tsub_le_self
  rw [w299230 S w316566, w299230 S w316566,
    w877101 S (w848115 hγ hm tsub_le_self) (w848115 hγ' hm tsub_le_self) (w848115 hγ hm w316566)
      (w848115 hγ' hm w316566) (fun i μ _ => w797792 hε i μ) (fun i μ _ => w797792 hε i μ) hE v,
    w852676 hγ hγ' hm, w852676 hγ hγ' hm]
  ring

theorem w802601 {γ γ' : ℝ → ℝ≥0} (hγ : w818276 p γ) (hγ' : w818276 p γ') (hm : m < n) {ε : ℝ≥0}
    (hε : ε ≤ 1) (hE : w369767 (v908891 E₁ E₂)) (v : OnePoint (ZMod p)) :
    dist (w662844 S n m ε γ E₁ E₂ v) (w662844 S n m ε γ' E₁ E₂ v) ^ 2 =
      (2 * m + ((1 - ε : ℝ≥0) : ℝ) ^ 2 + (ε : ℝ) ^ 2) * w629832 p γ γ' := by
  rw [w299230 S hε, w299230 S hε,
    w569116.w514141 S (w848115 hγ hm tsub_le_self) (w848115 hγ hm hε)
      (w848115 hγ' hm tsub_le_self) (w848115 hγ' hm hε) hE v,
    w900466 hγ hγ' hm, w900466 hγ hγ' hm]
  ring

theorem w440556 {γ γ' : ℝ → ℝ≥0} (hγ : w818276 p γ) (hγ' : w818276 p γ') (hm : m < n)
    (hE : w369767 (v908891 E₁ E₂)) (v : OnePoint (ZMod p)) :
    dist (w118096 S n m γ E₁ E₂ v) (w118096 S n m γ' E₁ E₂ v) ^ 2 = (2 * m + 1) * w629832 p γ γ' := by
  rw [w197391, w197391,
    w569116.w514141 S (w848115 hγ hm le_rfl) (w848115 hγ hm zero_le)
      (w848115 hγ' hm le_rfl) (w848115 hγ' hm zero_le) hE v,
    w900466 hγ hγ' hm, w900466 hγ hγ' hm]
  push_cast
  ring

theorem w508900 {ι : Type} (t : Finset ι) {γ : ι → ℝ → ℝ≥0} (hγ : ∀ i ∈ t, w818276 p (γ i))
    (hm : m < n) {ε : ℝ≥0} (hε : ε ≤ 1) (hE : w369767 (v908891 E₁ E₂)) (u : W.M.F) (v : OnePoint (ZMod p)) :
    ∑ i ∈ t, w530770 u (w662844 S n m ε (γ i) E₁ E₂ v) ≤ w530770 u (w662844 S n m ε (∑ i ∈ t, γ i) E₁ E₂ v) := by
  classical
  revert hγ
  refine Finset.induction_on t (fun _ => ?_) (fun a s ha ih h => ?_)
  · rw [Finset.sum_empty, Finset.sum_empty, w299230 S hε, w096126, w096126, w115828 S hE v,
      w087532]
  · have hs : ∀ i ∈ s, w818276 p (γ i) := fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      w417696 S (h a (Finset.mem_insert_self a s)) (w818276.v078602 hs) hm hε hE v]
    linarith [ih hs, w828581 u (w662844 S n m ε (γ a) E₁ E₂ v) (w662844 S n m ε (∑ i ∈ s, γ i) E₁ E₂ v)]

theorem w453031 {γ γ' : ℝ → ℝ≥0} (hγ : w818276 p γ) (hγ' : w818276 p γ') (hm : m < n)
    (hE : w369767 (v908891 E₁ E₂)) (w v : OnePoint (ZMod p)) :
    0 ≤ w530770 (w118096 S n m γ E₁ E₂ w) (w118096 S n m γ' E₁ E₂ v) := by
  rw [w197391, w197391]
  have w754179 : ∀ i, ∀ μ ∈ v383305 p, w870789 m 0 γ i μ ≤ w870789 m 1 γ i μ := fun i μ _ => w797792 zero_le i μ
  have w747106 : ∀ i, ∀ μ ∈ v383305 p, w870789 m 0 γ' i μ ≤ w870789 m 1 γ' i μ := fun i μ _ => w797792 zero_le i μ
  by_cases hwv : w = v
  · subst hwv
    rw [w877101 S (w848115 hγ hm le_rfl) (w848115 hγ' hm le_rfl) (w848115 hγ hm zero_le)
      (w848115 hγ' hm zero_le) w754179 w747106 hE w, w852676 hγ hγ' hm, w852676 hγ hγ' hm]
    have := w804123 (p := p) γ γ'
    positivity
  · rw [w299849 S (w848115 hγ hm le_rfl) (w848115 hγ' hm le_rfl) (w848115 hγ hm zero_le)
      (w848115 hγ' hm zero_le) w754179 w747106 hE hwv, w852676 hγ hγ' hm, w852676 hγ hγ' hm]
    have := w804123 (p := p) γ γ'
    positivity

end w883580.Cone
