module
public import P.M93284
public import P.M29024
public import P.M34875

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492 w883580.Cone.w954366 w883580.w264836

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : w131897 → ZMod (p ^ n)}

private theorem w019231 : w849085 n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

omit [W.IsDense] in
private theorem w188484 {f x y : ℝ → ℝ≥0} (θ : ℝ≥0) (hf : Measurable f) (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B)
    (hx : Measurable x) (hxb : ∃ B : ℝ≥0, ∀ μ, x μ ≤ B) (hy : Measurable y) (hyb : ∃ B : ℝ≥0, ∀ μ, y μ ≤ B)
    (hle : ∀ μ, θ * x μ ≤ f μ) :
    w025060 p (w883580.v036057 p (f - θ • x)) (w883580.v036057 p y) + θ * w025060 p (w883580.v036057 p x) (w883580.v036057 p y) =
      w025060 p (w883580.v036057 p f) (w883580.v036057 p y) := by
  have hd : Measurable (f - θ • x) := hf.sub (hx.const_smul θ)
  have hdb : ∃ B : ℝ≥0, ∀ μ, (f - θ • x) μ ≤ B := by
    obtain ⟨B, hB⟩ := hfb
    exact ⟨B, fun μ => tsub_le_self.trans (hB μ)⟩
  have w674330 := v817523 (p := p) (w136054 (p := p) hd hdb).1 (w136054 (p := p) hy hyb).1
  have w399631 := v817523 (p := p) (w136054 (p := p) hx hxb).1 (w136054 (p := p) hy hyb).1
  unfold w025060
  rw [← integral_const_mul, ← integral_add w674330 (w399631.const_mul _)]
  congr 1
  funext μ
  by_cases hμ : μ ∈ v383305 p
  · simp only [w883580.v036057, Set.indicator_of_mem hμ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [NNReal.coe_sub (hle μ)]
    push_cast
    ring
  · simp [w883580.v036057, Set.indicator_of_notMem hμ]

omit [W.IsDense] in
private theorem w937098 {U : Set ℝ} (hUI : U ⊆ v383305 p) :
    w025060 p (w883580.v036057 p (U.indicator 1)) (w883580.v036057 p (w868153 U)) = w254600 p (w868153 U) := by
  unfold w025060 w254600
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ U
  · simp [w883580.v036057, w868153, Set.indicator_of_mem (hUI hμ), Set.indicator_of_mem hμ]
  · simp [w883580.v036057, w868153, Set.indicator_of_notMem hμ]


theorem w758739 (hW : w356041) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ v383305 p) {lo hi : ℝ} (hlo : 0 < lo)
    (w930454 : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card) (hE : w369767 (v908891 E₁ E₂))
    {v : OnePoint (ZMod p)} (w573381 : v ∉ N) {L L' : w131897 → ZMod (p ^ n)} (hF : w999350 E₁ E₂ v L L') {r : ℝ → ℝ≥0} (hr : Measurable r) (w877478 : ∃ B : ℝ≥0, ∀ μ, r μ ≤ B) {t : ℝ≥0}
    (ht : (t : ℝ) ≤ hi) (w592256 : ∀ μ ∈ U, t ≤ r μ) :
    m * w025060 p (w883580.v036057 p r) (w868153 U) + t * w254600 p (w868153 U) * (1 - 3 * (N.card : ℝ)⁻¹ - (2 * m + 1) * (1 - lo / hi)) ≤
      w628217.v748064 (v343061 (K := w702044 p) p v) (w255659 S n (w398937 n r) L) (w045069 S n N U m E₁ E₂) := by
  classical
  have w257914 := w999350.w291054 hE hF
  have hL : w369767 L := w369767.v206528 w257914
  have hL' : w369767 L' := w369767.snd w257914
  have hgm : Measurable (w868153 U) := (measurable_real_toNNReal).indicator hU
  have hgb : ∃ B : ℝ≥0, ∀ μ, w868153 U μ ≤ B := ⟨hi.toNNReal, fun μ => by
    by_cases hμ : μ ∈ U
    · simp only [w868153, Set.indicator_of_mem hμ]
      exact Real.toNNReal_le_toNNReal (w930454 hμ).2
    · simp [w868153, Set.indicator_of_notMem hμ]⟩
  have w400513 : Measurable (U.indicator (1 : ℝ → ℝ≥0)) := measurable_const.indicator hU
  have h1b : ∃ B : ℝ≥0, ∀ μ, U.indicator (1 : ℝ → ℝ≥0) μ ≤ B := ⟨1, fun μ => by
    by_cases hμ : μ ∈ U <;> simp [hμ]⟩
  have hle : ∀ μ, t * U.indicator (1 : ℝ → ℝ≥0) μ ≤ r μ := fun μ => by
    by_cases hμ : μ ∈ U
    · simpa [hμ] using w592256 μ hμ
    · simp [hμ]
  set d : ℝ → ℝ≥0 := r - t • U.indicator 1 with w257869
  have hdm : Measurable d := hr.sub (w400513.const_smul t)
  have hdb : ∃ B : ℝ≥0, ∀ μ, d μ ≤ B := by
    obtain ⟨B, hB⟩ := w877478
    exact ⟨B, fun μ => tsub_le_self.trans (hB μ)⟩
  have hx := w908911 (n := n) w400513 h1b
  have hxt : w849085 n (t • w398937 n (U.indicator (1 : ℝ → ℝ≥0))) := by
    obtain ⟨hm', ⟨B, hB⟩, hd', hz⟩ := hx
    refine ⟨fun i => (hm' i).const_smul t, ⟨t * B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hB i μ) zero_le
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hd' i μ) zero_le
    · simp [hz i hi]
  have hd := w908911 (n := n) hdm hdb
  have hsplit : w398937 n r = t • w398937 n (U.indicator 1) + w398937 n d := by
    funext i μ
    simp only [w398937, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs
    · simp only [w257869, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [add_tsub_cancel_of_le (hle μ)]
    · simp
  have hb := w145082 (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := w145082 (n := n) hW hU hUI (j := m) (by omega)
  have hint : ∀ i, ∀ μ ∈ v383305 p, w398937 m (w868153 U) i μ ≤ w398937 (m + 1) (w868153 U) i μ ∧
      w398937 (m + 1) (w868153 U) (i + 1) μ ≤ w398937 m (w868153 U) i μ := by
    intro i μ _
    simp only [w398937]
    constructor <;> split_ifs <;> first | exact le_rfl | exact zero_le | omega
  have w220781 : ∀ w, (m : ℝ) * (w025060 p (w883580.v036057 p r) (w868153 U) - t * w254600 p (w868153 U)) ≤
      w530770 (w255659 S n (w398937 n d) L)
        (w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂ w) := by
    intro w
    have h := w566930 S hd w019231 hb he hint hE hF w
    rw [w549911 S hL', w360789, add_zero] at h
    have hz : ∀ i ∈ Finset.range n, w025060 p (w883580.v036057 p (w398937 n d i ⊓ (0 : ℕ → ℝ → ℝ≥0) i))
        (w883580.v036057 p (w398937 (m + 1) (w868153 U) i - w398937 m (w868153 U) i)) = 0 := by
      intro i _
      have h0 : w398937 n d i ⊓ (0 : ℕ → ℝ → ℝ≥0) i = 0 := by
        funext μ
        simp
      rw [h0, w214466, w714753, w620427]
    rw [Finset.sum_eq_zero hz, add_zero] at h
    refine le_trans (le_of_eq ?_) h
    have hsub := w188484 (p := p) t hr w877478 w400513 h1b hgm hgb hle
    rw [w937098 hUI, w554275 hUI] at hsub
    unfold v376252
    have hs : ∀ i ∈ Finset.range n, w025060 p (w883580.v036057 p (w398937 n d i)) (w883580.v036057 p (w398937 m (w868153 U) i)) =
        if i < m then w025060 p (w883580.v036057 p d) (w868153 U) else 0 := by
      intro i hi
      have w660186 : i < n := Finset.mem_range.1 hi
      simp only [w398937, w660186, ite_true]
      split_ifs
      · rw [w554275 hUI]
      · rw [w214466, w620427]
    rw [Finset.sum_congr rfl hs, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hf : (Finset.range n).filter (fun i => i < m) = Finset.range m := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hf, Finset.card_range, w257869]
    rw [← hsub]
    ring
  set ξ := w045069 S n N U m E₁ E₂ with w705032
  have w128625 : 0 < N.card := by omega
  have w595136 : (0 : ℝ) < N.card := by exact_mod_cast w128625
  have hsum : (N.card : ℝ) * ((m : ℝ) * (w025060 p (w883580.v036057 p r) (w868153 U) - t * w254600 p (w868153 U))) ≤
      ∑ w ∈ N, w530770 (w255659 S n (w398937 n d) L)
        (w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂ w) := by
    have h := Finset.card_nsmul_le_sum N (fun w => w530770 (w255659 S n (w398937 n d) L)
        (w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂ w)) _ (fun w _ => w220781 w)
    simpa [nsmul_eq_mul] using h
  have hgen := w478053 S hW hU hUI hm hk hE (w255659 S n (w398937 n d) L)
  have w728969 : (m : ℝ) * (w025060 p (w883580.v036057 p r) (w868153 U) - t * w254600 p (w868153 U)) ≤
      w530770 (w628217.w220534 _ (w255659 S n (w398937 n d) L)) ξ := by
    have h2 : (N.card : ℝ)⁻¹ * ((N.card : ℝ) * ((m : ℝ) * (w025060 p (w883580.v036057 p r) (w868153 U) - t * w254600 p (w868153 U)))) ≤
        (N.card : ℝ)⁻¹ * ∑ w ∈ N, w530770 (w255659 S n (w398937 n d) L)
          (w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂ w) :=
      mul_le_mul_of_nonneg_left hsum (inv_pos.mpr w595136).le
    rw [← mul_assoc, inv_mul_cancel₀ w595136.ne', one_mul] at h2
    exact h2.trans hgen
  have w359813 := w883580.w264836.w752840 S hW hU hUI hlo w930454 hm hk hE w573381 hF ht
  have w046396 := w628217.w935685 ξ (v343061 (K := w702044 p) p v) (t • w255659 S n (w398937 n (U.indicator 1)) L)
    (w255659 S n (w398937 n d) L)
  rw [hsplit, w890105 S hxt hd hL, w524991 S hx t hL]
  nlinarith [w046396, w728969, w359813]

end w883580.Cone
