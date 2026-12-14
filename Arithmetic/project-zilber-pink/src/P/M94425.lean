import Mathlib
import P.M33870
import P.M96595
import P.M43736

namespace v648205

namespace w507089

namespace v900284

open NumberField NumberField.InfinitePlace

noncomputable section

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

open scoped Classical in
theorem w180857 (χ : Gal(M/K) →* ℂˣ) {m : Ideal (𝓞 K)} (hm : m ≠ ⊥)
    (w477261 : ∀ a : 𝓞 K, a ≠ 0 → a - 1 ∈ m →
      w484103 K M χ (Ideal.span {a}) =
        ∏ v ∈ w685162 K M, w527396 (embedding_of_isReal v.2 (a : K))) :
    ∃ c : w043154 K, c.modulus = m ∧ c.w340140 = w685162 K M ∧
      ∀ I : Ideal (𝓞 K), c.toFun I = if I ≠ ⊥ ∧ IsCoprime I m then w484103 K M χ I else 0 := by
  classical
  have w107972 : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I m → w484103 K M χ I ≠ 0 := by
    intro I _ _ h
    have := w939781 (K := K) (M := M) χ I
    rw [h, norm_zero] at this
    exact zero_ne_one this
  refine ⟨{
    toFun := fun I => if I ≠ ⊥ ∧ IsCoprime I m then w484103 K M χ I else 0
    modulus := m
    w340140 := w685162 K M
    w980209 := hm
    map_top := ?_
    map_mul := ?_
    norm_le_one := ?_
    eq_zero_iff := ?_
    map_span := ?_ }, rfl, rfl, fun I => rfl⟩
  · have h1 : (⊤ : Ideal (𝓞 K)) ≠ ⊥ := top_ne_bot
    have h2 : IsCoprime (⊤ : Ideal (𝓞 K)) m := by
      rw [← Ideal.one_eq_top]; exact isCoprime_one_left
    simp only [ne_eq, h1, not_false_eq_true, h2, and_self, ite_true]
    exact w985646 χ
  · intro I J
    by_cases hI : I = ⊥
    · subst hI; simp
    by_cases w513829 : J = ⊥
    · subst w513829; simp
    have hIJ : I * J ≠ ⊥ := by
      intro h
      rcases Ideal.mul_eq_bot.mp h with h | h
      · exact hI h
      · exact w513829 h
    by_cases w906234 : IsCoprime I m
    · by_cases w277847 : IsCoprime J m
      · have hc : IsCoprime (I * J) m := IsCoprime.mul_left w906234 w277847
        simp only [ne_eq, hI, w513829, hIJ, not_false_eq_true, w906234, w277847, hc, and_self, ite_true]
        exact w782079 χ hI w513829
      · have hc : ¬ IsCoprime (I * J) m := fun h => w277847 (IsCoprime.of_mul_left_right h)
        simp [w513829, w277847, hc]
    · have hc : ¬ IsCoprime (I * J) m := fun h => w906234 (IsCoprime.of_mul_left_left h)
      simp [hI, w906234, hc]
  · intro I
    split_ifs
    · exact (w939781 χ I).le
    · simp
  · intro I hI
    by_cases hc : IsCoprime I m
    · simp only [ne_eq, hI, not_false_eq_true, hc, and_self, ite_true, not_true_eq_false,
        iff_false]
      exact w107972 I hI hc
    · simp [hI, hc]
  · intro a ha ham
    have hI : Ideal.span {a} ≠ ⊥ := by
      rw [ne_eq, Ideal.span_singleton_eq_bot]; exact ha
    have hc : IsCoprime (Ideal.span {a}) m := by
      rw [Ideal.isCoprime_iff_sup_eq]
      rw [Ideal.eq_top_iff_one]
      have h1 : a ∈ Ideal.span {a} ⊔ m := Ideal.mem_sup_left (Ideal.mem_span_singleton_self a)
      have h2 : a - 1 ∈ Ideal.span {a} ⊔ m := Ideal.mem_sup_right ham
      have := Submodule.sub_mem _ h1 h2
      simpa using this
    simp only [ne_eq, hI, not_false_eq_true, hc, and_self, ite_true]
    exact w477261 a ha ham

end

end v900284

end w507089

end v648205
