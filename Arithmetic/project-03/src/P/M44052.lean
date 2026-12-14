module
public import P.M77800
public import P.M24412

@[expose] public section

noncomputable section
namespace w387988.w898504.w722867
open Finset NumberField IsDedekindDomain
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (P : Finset (HeightOneSpectrum (𝓞 K))) (A C : Finset K)

theorem w382510 {n n' : HeightOneSpectrum (𝓞 K) → ℤ} (hn : n ≤ n') {a a' : K}
    (h : v711957 P n' a = v711957 P n' a') : v711957 P n a = v711957 P n a' := by
  funext q
  by_cases hq : q ∈ P
  · rw [w944816.w861951 q n a a' hq]
    have h' := congrFun h q
    rw [w944816.w861951 q n' a a' hq] at h'
    exact w944816.w534520 q (hn q) h'
  · simp [v711957, hq]

theorem w338934 (σ : v750023 K) (hσ : σ.v225906 P A C) {A'' : Finset K} (hA : A'' ⊆ σ.A') (w713276 : A''.Nonempty)
    {n' : HeightOneSpectrum (𝓞 K) → ℤ} (hn : σ.n ≤ n') :
    (⟨A'', n', σ.lam, σ.mu, σ.F⟩ : v750023 K).v225906 P A C := by
  obtain ⟨hsub, _, hF, hF₂, w176862⟩ := hσ
  refine ⟨hA.trans hsub, w713276, fun a ha a' ha' c hc c' hc' => hF a (hA ha) a' (hA ha') c hc c' hc',
    fun a ha a' ha' c hc c' hc' => hF₂ a (hA ha) a' (hA ha') c hc c' hc', fun a ha a' ha' c hc h => ?_⟩
  exact w176862 a (hA ha) a' (hA ha') c hc (w382510 P hn h)

theorem w071289 (σ : v750023 K) (hσ : σ.v225906 P A C) (q : HeightOneSpectrum (𝓞 K)) (τ₂ : v750023 K)
    (h₂ : τ₂.A' = ∅) (hn₂ : σ.n ≤ τ₂.n) (hl₂ : τ₂.lam ≤ σ.lam) (hm₂ : τ₂.mu ≤ σ.mu) (hF₂ : τ₂.F ≤ σ.F) :
    v750023.v155653 P A C σ ⟨σ.A', Function.update σ.n q (σ.n q + 1), σ.lam, σ.mu, σ.F⟩ τ₂ := by
  have hle : σ.n ≤ Function.update σ.n q (σ.n q + 1) := by
    intro q'
    by_cases hq : q' = q
    · subst hq
      simp
    · simp [Function.update_of_ne hq]
  refine ⟨w338934 P A C σ hσ subset_rfl hσ.2.1 hle, Or.inl h₂, by simp [h₂], by simp [h₂], ?_⟩
  intro τ hτ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
  rcases hτ with rfl | rfl
  · exact ⟨hle, le_rfl, le_rfl, le_rfl⟩
  · exact ⟨hn₂, hl₂, hm₂, hF₂⟩

theorem w629016 (σ : v750023 K) (hσ : σ.v225906 P A C) {A₁ : Finset K} (hA : A₁ ⊆ σ.A') (w713276 : A₁.Nonempty)
    {n₁ : HeightOneSpectrum (𝓞 K) → ℤ} (hn : σ.n ≤ n₁) :
    v750023.v155653 P A C σ ⟨A₁, n₁, σ.lam, σ.mu, σ.F⟩ ⟨σ.A' \ A₁, σ.n, σ.lam, σ.mu, σ.F⟩ := by
  refine ⟨w338934 P A C σ hσ hA w713276 hn, ?_, disjoint_sdiff, union_sdiff_of_subset hA, ?_⟩
  · rcases (σ.A' \ A₁).eq_empty_or_nonempty with h | h
    · exact Or.inl h
    · exact Or.inr (w338934 P A C σ hσ sdiff_subset h le_rfl)
  · intro τ hτ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
    rcases hτ with rfl | rfl
    · exact ⟨hn, le_rfl, le_rfl, le_rfl⟩
    · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩

end w387988.w898504.w722867
