module
public import P.M46702
public import P.M54226
public import P.M34344

@[expose] public section

namespace w439130.v648205.w626428
open MvPolynomial w300425

theorem w865985 : w790625 := by
  intro f k a htop ha hk hm
  obtain ⟨c, R, hc, hR, hfR⟩ := w173877 f k a (by omega) htop ha hm
  obtain ⟨K, τ, α, α', hαa, hαα', w740072, w632879, hfix, hsum, w728137⟩ := w101649 a ha
  have hq : map (algebraMap ℚ K) (w040228 a) = (X 0 - C α * X 1) * (X 0 - C α' * X 1) := by
    have h1 : algebraMap ℚ K ((minpoly ℚ a).coeff 1) = -(α + α') := by rw [hsum, neg_neg]
    simp only [w040228, map_add, map_mul, map_pow, map_X, map_C, h1, ← w728137]
    simp only [C_neg, C_add]
    ring
  have hf : map (algebraMap ℚ K) f =
      C (algebraMap ℚ K c) * ((X 0 - C α * X 1) * (X 0 - C α' * X 1)) ^ k +
        map (algebraMap ℚ K) R := by
    rw [hfR, map_add, map_mul, map_pow, map_C, hq]
  have hRK : (map (algebraMap ℚ K) R).totalDegree < 2 * k := by
    rwa [totalDegree, support_map_of_injective _ (algebraMap ℚ K).injective]
  rcases v537254 τ α α' hαα' w740072 w632879 hfix f k hk c hc _ hRK hf with h | ⟨F, b, hFf, hsupp, w058584, hlt⟩
  · exact Or.inl h
  · right
    set j : K →+* ℝ := (IntermediateField.val K).toRingHom with w882727
    have hj : Function.Injective j := j.injective
    have w110581 : j α = a := hαa
    refine ⟨j b, map j F, j α', j (τ b), fun h => hαα' (hj (h.trans w110581.symm).symm), ?_, ?_, ?_, ?_⟩
    · have h1 : map (algebraMap ℚ ℝ) f = map j (map (algebraMap ℚ K) f) := by
        have : j.comp (algebraMap ℚ K) = algebraMap ℚ ℝ := RingHom.ext_rat _ _
        rw [map_map, this]
      rw [h1, hFf, w223317, w110581]
      rfl
    · intro m hm'
      rw [support_map_of_injective _ hj] at hm'
      exact hsupp m hm'
    · rw [support_map_of_injective _ hj]; exact w058584
    · rw [support_map_of_injective _ hj]; exact hlt

end w439130.v648205.w626428
