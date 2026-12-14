import P.M30367

noncomputable section
namespace w439130.w618655.w584360
open w902588 w497509
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] [w030724 k K] (L : w325526)

omit [w030724 k K] in
theorem w557550 (X : Frame k K) : ∀ c : k, X.x ≠ algebraMap k K c := by
  intro c h
  have := X.hD
  rw [h, Derivation.map_algebraMap] at this
  exact zero_ne_one this

omit [w030724 k K] in
theorem v750773 (X : Frame k K) : X.x ≠ 0 := by
  have := w557550 X 0
  rwa [map_zero] at this

include L

theorem w132736 (X : Frame k K) (P : w877358 k K) : ∃ (z : K) (w094225 : Derivation k K K),
    P.v121985 z = 1 ∧ w094225 z = 1 ∧ (∀ f, X.D f = X.D z * w094225 f) ∧ X.K P = -P.v121985 (X.D z) := by
  obtain ⟨z, hz⟩ := L.w477299 k K P
  obtain ⟨w094225, hDz⟩ := L.w348956 k K z (w682435 L hz)
  refine ⟨z, w094225, hz, hDz, fun f => ?_, L.w381394 k K X P z hz⟩
  have h := L.w302471 k K w094225 X.D z hDz
  conv_lhs => rw [h]
  rw [Derivation.smul_apply, smul_eq_mul]

theorem v976526 (P : w877358 k K) : P.v121985 (1 : K) = 0 := by
  have := L.w041664 k K P 1 one_ne_zero
  rwa [map_one] at this

theorem w771286 (X : Frame k K) (P : w877358 k K) :
    max 0 (-X.K P) ≤ 2 * max 0 (-P.v121985 X.x) ∧ (X.K P < 0 → P.v121985 X.x < 0) := by
  obtain ⟨z, w094225, hz, hDz, w162464, hK⟩ := w132736 L X P
  have h1 : X.D z * w094225 X.x = 1 := by rw [← w162464]; exact X.hD
  have ha : X.D z ≠ 0 := left_ne_zero_of_mul_eq_one h1
  have hb : w094225 X.x ≠ 0 := right_ne_zero_of_mul_eq_one h1
  have h2 := L.w633397 k K P _ _ ha hb
  rw [h1, v976526 L] at h2
  have hx := v750773 X
  by_cases h0 : 0 ≤ P.v121985 X.x
  · have h3 := w088531 L hz w094225 hDz (Or.inr h0 : P.v494659 0 X.x)
    rcases h3 with h3 | h3
    · exact absurd h3 hb
    refine ⟨?_, fun h => absurd h (by omega)⟩
    simp only [max_def]; split_ifs <;> omega
  · have h3 := w141374 L hz w094225 hDz hx
    rcases h3 with h3 | h3
    · exact absurd h3 hb
    refine ⟨?_, fun _ => by omega⟩
    simp only [max_def]; split_ifs <;> omega

theorem w570667 (X : Frame k K) (P : w877358 k K) {f : K} (hf : f ≠ 0) (hD : X.D f ≠ 0) :
    max 0 (-P.v121985 (X.D f)) ≤ max 0 (X.K P) + 2 * max 0 (-P.v121985 f) := by
  obtain ⟨z, w094225, hz, hDz, w162464, hK⟩ := w132736 L X P
  rw [w162464] at hD ⊢
  have ha : X.D z ≠ 0 := (mul_ne_zero_iff.mp hD).1
  have hb : w094225 f ≠ 0 := (mul_ne_zero_iff.mp hD).2
  rw [L.w633397 k K P _ _ ha hb]
  by_cases h0 : 0 ≤ P.v121985 f
  · have h3 := w088531 L hz w094225 hDz (Or.inr h0 : P.v494659 0 f)
    rcases h3 with h3 | h3
    · exact absurd h3 hb
    simp only [max_def]; split_ifs <;> omega
  · have h3 := w141374 L hz w094225 hDz hf
    rcases h3 with h3 | h3
    · exact absurd h3 hb
    simp only [max_def]; split_ifs <;> omega

end w439130.w618655.w584360
