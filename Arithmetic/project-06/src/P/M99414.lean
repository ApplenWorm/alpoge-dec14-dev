import P.M29261

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w735106.v105787
open w357961 MvPolynomial NumberField v896959

namespace v665907

variable {F : Type} [Field F] [NumberField F]

theorem w779849 (x : 𝓞 F) : 0 ≤ w168457 x :=
  Real.log_nonneg (le_max_left _ _)

theorem w214858 : w168457 (0 : 𝓞 F) = 0 := by
  simp [w168457, house]

theorem w410022 : w168457 (-1 : 𝓞 F) = 0 := by
  have h : house (-1 : F) = 1 := by
    simpa using house_intCast (K := F) (-1)
  simp [w168457, h]

theorem w205132 {R σ τ : Type} [CommSemiring R] {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ R) (a : τ →₀ ℕ) :
    (∃ b, (rename f P).coeff a = P.coeff b) ∨ (rename f P).coeff a = 0 := by
  by_cases h : ∃ b : σ →₀ ℕ, Finsupp.mapDomain f b = a
  · obtain ⟨b, rfl⟩ := h
    exact Or.inl ⟨b, coeff_rename_mapDomain f hf P b⟩
  · refine Or.inr (coeff_rename_eq_zero f P a fun b hb => (h ⟨b, hb⟩).elim)

theorem w188559 {ι : Type} {k Q Q' : ℕ} {J : ℝ} (hk : 1 ≤ k) (hQ : Q' ≤ Q) (w513829 : 0 < J)
    {s : ℕ} (P : MvPolynomial ι (𝓞 F)) (hP : w837088 k Q J P) :
    w837088 (w368313 k) Q' (2 * J) (rename (Sum.inl : ι → w203952 ι s) P) := by
  refine ⟨?_, fun a => ?_⟩
  · refine (totalDegree_rename_le _ _).trans (hP.1.trans ?_)
    unfold w368313
    nlinarith
  · have key : ∀ x : 𝓞 F, (Q : ℝ) * w168457 x ≤ J → (Q' : ℝ) * w168457 x ≤ 2 * J := fun x hx => by
      have : (Q' : ℝ) * w168457 x ≤ Q * w168457 x :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hQ) (w779849 x)
      linarith
    rcases w205132 Sum.inl_injective P a with ⟨b, hb⟩ | hb
    · rw [hb]; exact key _ (hP.2 b)
    · rw [hb, w214858]; linarith

theorem w866285 {σ : Type} (c : 𝓞 F) {x y w : σ} (hy : x ≠ y) (hw : x ≠ w) (a : σ →₀ ℕ) :
    (C c * X x - X y * X w : MvPolynomial σ (𝓞 F)).coeff a = c ∨
      (C c * X x - X y * X w : MvPolynomial σ (𝓞 F)).coeff a = -1 ∨
      (C c * X x - X y * X w : MvPolynomial σ (𝓞 F)).coeff a = 0 := by
  classical
  have w477127 : (X y * X w : MvPolynomial σ (𝓞 F)) = monomial (Finsupp.single y 1 + Finsupp.single w 1) 1 := by
    simp [X, monomial_mul_monomial]
  rw [coeff_sub, coeff_C_mul, w477127, coeff_X, coeff_monomial]
  by_cases h1 : Finsupp.single x 1 = a
  · have h2 : ¬ Finsupp.single y 1 + Finsupp.single w 1 = a := by
      subst h1
      intro h
      have := congrArg (fun g : σ →₀ ℕ => g x) h
      simp [hy, hw] at this
    simp [h1, h2]
  · by_cases h2 : Finsupp.single y 1 + Finsupp.single w 1 = a <;> simp [h1, h2]

end v665907

open v665907 in
theorem w150684 : w455984 := by
  intro F _ _ ι κ s k Q Q' J z ρ u U V m hk hQ w513829 hρ hm i
  rcases i with i | j
  · refine ⟨w188559 hk hQ w513829 (ρ i) (hρ i).1, ?_⟩
    simp only [w170455, Sum.elim_inl, eval_rename]
    exact (hρ i).2
  · refine ⟨⟨?_, fun a => ?_⟩, ?_⟩
    · simp only [w170455, Sum.elim_inr]
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C, totalDegree_X]
        unfold w368313; nlinarith
      · refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_X, totalDegree_X]
        unfold w368313; nlinarith
    · simp only [w170455, Sum.elim_inr]
      rcases w866285 (m j) (x := (Sum.inl (u j) : w203952 ι s))
          (y := Sum.inr (Sum.inl j)) (w := Sum.inr (Sum.inr j)) Sum.inl_ne_inr Sum.inl_ne_inr a
        with h | h | h
      · rw [h]; exact (hm j).2
      · rw [h, w410022]; linarith
      · rw [h, w214858]; linarith
    · simp [w170455, w751433, (hm j).1]

end w439130.w906888.w735106.v105787
