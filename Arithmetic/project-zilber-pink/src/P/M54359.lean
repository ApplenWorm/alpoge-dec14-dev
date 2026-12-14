module

public import P.M69870
public import P.M01645
public import P.M86313
public import P.M04597
public import P.M31423

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w357961.w080701 w903466 w904492

variable {p : ℕ} [Fact p.Prime]

theorem w715836 (hW : w356041) {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ β, w849085 n (A β)) {α γ : σ} (hαγ : α ≠ γ) {k : ℕ} (hk : 3 ≤ k)
    (hsupp : ∀ β m μ, A β m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hac : ∀ i, ∀ μ ∈ w357961.w560388.v383305 p, A γ i μ ≤ A α i μ ∧ A α (i + 1) μ ≤ A γ i μ)
    (hd : ∀ m, ∀ μ ∈ w357961.w560388.v383305 p, A α m μ = A γ m μ ∨ (2 * μ / k ≤ (A α m μ : ℝ) - A γ m μ ∧ (A α m μ : ℝ) - A γ m μ ≤ μ)) :
    ∀ β, w849085 n ((Function.update (Function.update A α (A α - Cone.w518974 k (A α) (A γ))) γ
        (A γ + Cone.w518974 k (A α) (A γ))) β) := by
  have w743437 : w357961.w560388.v383305 p = Set.Ioo 1 (p : ℝ) := hW.1 p
  have hoff : ∀ β m μ, μ ∉ w357961.w560388.v383305 p → A β m μ = 0 := by
    intro β m μ hμ
    by_contra h
    exact hμ (w743437 ▸ hsupp β m μ h)
  set t := Cone.w518974 k (A α) (A γ) with ht
  have w751898 : ∀ m μ, μ ∉ w357961.w560388.v383305 p → t m μ = 0 := by
    intro m μ hμ
    simp [ht, Cone.w518974, hoff α m μ hμ, hoff γ m μ hμ]
  have w532320 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have w161048 : ∀ m μ, (t m μ : ℝ) + t m μ ≤ (A α m μ : ℝ) - A γ m μ := by
    intro m μ
    by_cases hμ : μ ∈ w357961.w560388.v383305 p
    · rcases hd m μ hμ with h | ⟨h1, _⟩
      · simp [ht, Cone.w518974, h]
      · have w713276 : A α m μ ≠ A γ m μ := by
          intro h; rw [h, sub_self] at h1
          have : (0 : ℝ) < 2 * μ / k := by
            have : (1 : ℝ) < μ := by rw [w743437] at hμ; exact hμ.1
            positivity
          linarith
        have hμ0 : 0 ≤ μ := by rw [w743437] at hμ; linarith [hμ.1]
        simp only [ht, Cone.w518974, w713276, if_false]
        rw [NNReal.coe_div, Real.coe_toNNReal _ hμ0]
        have : μ / k + μ / k = 2 * μ / k := by ring
        push_cast
        linarith
    · simp [w751898 m μ hμ, hoff α m μ hμ, hoff γ m μ hμ]
  have hmeas : ∀ m, Measurable (t m) := by
    intro m
    have h1 : MeasurableSet {μ | A α m μ = A γ m μ} :=
      measurableSet_eq_fun ((hA α).1 m) ((hA γ).1 m)
    exact Measurable.ite h1 measurable_const (measurable_real_toNNReal.div_const _)
  have w396359 : ∀ m μ, (0 : ℝ) ≤ t m μ := fun m μ => (t m μ).2
  have w842995 : ∀ m μ, t m μ ≤ A α m μ := by
    intro m μ
    have := w161048 m μ
    have h2 := w396359 m μ
    have h3 : (0 : ℝ) ≤ A γ m μ := (A γ m μ).2
    exact_mod_cast (by linarith : (t m μ : ℝ) ≤ A α m μ)
  have hchain : ∀ m μ, (A α (m + 1) μ : ℝ) ≤ A γ m μ := by
    intro m μ
    by_cases hμ : μ ∈ w357961.w560388.v383305 p
    · exact_mod_cast (hac m μ hμ).2
    · simp [hoff α (m + 1) μ hμ, hoff γ m μ hμ]
  have w855351 : ∀ m μ, (A α (m + 1) μ : ℝ) - t (m + 1) μ ≤ A α m μ - t m μ := by
    intro m μ
    have h1 := w161048 m μ
    have h2 := w396359 (m + 1) μ
    have h3 := hchain m μ
    have h4 := w396359 m μ
    linarith
  have w653430 : ∀ m μ, (A γ (m + 1) μ : ℝ) + t (m + 1) μ ≤ A γ m μ + t m μ := by
    intro m μ
    have h1 := w161048 (m + 1) μ
    have h2 := w396359 (m + 1) μ
    have h3 := hchain m μ
    have h4 := w396359 m μ
    linarith
  have w158926 : ∀ m, n ≤ m → t m = 0 := by
    intro m hm
    funext μ
    simp [ht, Cone.w518974, (hA α).2.2.2 m hm, (hA γ).2.2.2 m hm]
  have hsa : w849085 n (A α - t) := by
    refine ⟨fun m => ((hA α).1 m).sub (hmeas m), ?_, ?_, ?_⟩
    · obtain ⟨B, hB⟩ := (hA α).2.1
      exact ⟨B, fun m μ => (tsub_le_self).trans (hB m μ)⟩
    · intro m μ
      have e1 : ((A α - t) (m + 1) μ : ℝ) = A α (m + 1) μ - t (m + 1) μ := by
        simp only [Pi.sub_apply]; exact NNReal.coe_sub (w842995 (m + 1) μ)
      have e2 : ((A α - t) m μ : ℝ) = A α m μ - t m μ := by
        simp only [Pi.sub_apply]; exact NNReal.coe_sub (w842995 m μ)
      have := w855351 m μ
      exact_mod_cast (show ((A α - t) (m + 1) μ : ℝ) ≤ (A α - t) m μ by rw [e1, e2]; exact this)
    · intro m hm
      show A α m - t m = 0
      rw [w158926 m hm, (hA α).2.2.2 m hm]
      simp
  have w890153 : w849085 n (A γ + t) := by
    refine ⟨fun m => ((hA γ).1 m).add (hmeas m), ?_, ?_, ?_⟩
    · obtain ⟨B, hB⟩ := (hA α).2.1
      obtain ⟨B', hB'⟩ := (hA γ).2.1
      refine ⟨B' + B, fun m μ => add_le_add (hB' m μ) ((w842995 m μ).trans (hB m μ))⟩
    · intro m μ
      have := w653430 m μ
      exact_mod_cast this
    · intro m hm
      show A γ m + t m = 0
      rw [w158926 m hm, (hA γ).2.2.2 m hm]
      simp
  intro β
  by_cases w223819 : β = γ
  · subst w223819
    simpa [Function.update_apply] using w890153
  · by_cases hβα : β = α
    · subst hβα
      simpa [Function.update_apply, w223819] using hsa
    · simpa [Function.update_apply, w223819, hβα] using hA β

theorem w179440 (hW : w356041) {n : ℕ} {T w139207 lo hi : ℝ} (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
    {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ β, w849085 n (A β)) {α γ : σ} (hαγ : α ≠ γ) {k : ℕ} (hk : 3 ≤ k) (hhi : hi ≤ w139207)
    (hac : ∀ i, ∀ μ ∈ w357961.w560388.v383305 p, A γ i μ ≤ A α i μ ∧ A α (i + 1) μ ≤ A γ i μ)
    (w328243 : ∀ m μ, (A α m μ : ℝ) - A γ m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ (A α m μ : ℝ) - A γ m μ ∧
      (A α m μ : ℝ) - A γ m μ ≤ μ) (hlo : 0 < lo) (hlh : lo ≤ hi) :
    (k : ℝ) * √(∑ β, Cone.w521941 p n ((Function.update (Function.update A α (A α - Cone.w518974 k (A α) (A γ))) γ
        (A γ + Cone.w518974 k (A α) (A γ))) β) (A β)) ≤ 2 * w139207 * T := by
  exact w893073 hW hT hn hA hαγ hk hhi hac w328243 hlo hlh

end w883580
