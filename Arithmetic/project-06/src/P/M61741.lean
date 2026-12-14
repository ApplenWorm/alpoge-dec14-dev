import P.M75211

noncomputable section
namespace w439130.w906888.w042895.v999155
open NumberField Module w439130.v896959 w439130.w906888

namespace w062039
variable {F : Type} [Field F] [NumberField F]

theorem w881864 (x : F) (w : InfinitePlace F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq w x]
  have h := norm_le_pi_norm (canonicalEmbedding F x) w.embedding
  have h2 : ‖w.embedding x‖ ≤ ‖canonicalEmbedding F x‖ := by simpa using h
  exact h2

theorem w220405 (x : F) {B : ℝ} (hB : 0 ≤ B) (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  refine (pi_norm_le_iff_of_nonneg hB).2 fun φ => ?_
  have e : (canonicalEmbedding F x) φ = φ x := by simp
  rw [e]
  have := h (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply] at this

theorem w987430 {x : 𝓞 F} {C K : ℝ} (hC : 1 ≤ C) (hK : 1 ≤ K)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ C * K) : w168457 x ≤ Real.log C + Real.log K := by
  unfold w168457
  rw [← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity)
    (max_le (by nlinarith) (w220405 _ (by positivity) h))

theorem w248211 (hμ : 2 ≤ w640820 F) : Real.log (w640820 F) ≤ w422681 F :=
  Real.log_le_log (by linarith) (by linarith)

omit [NumberField F] in
theorem w173307 (w : InfinitePlace F) (x y : F) : w (x * y) = w x * w y := by
  rw [← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq,
    ← InfinitePlace.norm_embedding_eq, map_mul, norm_mul]

theorem w489629 (w : InfinitePlace F) (x y : F) : w (x - y) ≤ w x + w y := by
  rw [← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq,
    ← InfinitePlace.norm_embedding_eq, map_sub]
  exact norm_sub_le _ _

end w062039

open w062039 in
theorem w038023 (hR : w407550) (hC : w495716) : w062039 := by
  intro F _ _ β ζ s₀ φ hζ hφ hw
  obtain ⟨c, hc⟩ := hR F ζ φ hφ
  have hμ : 2 ≤ w640820 F := (hC F).2.1
  have w463900 := w248211 hμ
  refine ⟨ζ - c * φ, c * β, by rw [← hζ]; ring, ?_, ?_⟩
  · have h := w987430 (x := ζ - c * φ) (by linarith) (le_max_left 1 (house (φ : F))) fun w =>
      (hc w).trans (mul_le_mul_of_nonneg_left ((w881864 _ w).trans (le_max_right _ _)) (by linarith))
    have e : w168457 φ = Real.log (max 1 (house (φ : F))) := rfl
    linarith
  · have hM : ∀ w : InfinitePlace F, w ((c * β : 𝓞 F) : F) ≤
        (3 * w640820 F) * (max 1 (house (s₀ : F)) * max 1 (house (β : F))) := by
      intro w
      have h1 := hw w
      have hs := (w881864 (s₀ : F) w).trans (le_max_right 1 _)
      have hb := (w881864 (β : F) w).trans (le_max_right 1 _)
      have hs1 := le_max_left 1 (house (s₀ : F))
      have hb1 := le_max_left 1 (house (β : F))
      have hrel : ((c * β : 𝓞 F) : F) * φ = (s₀ : F) - ((ζ - c * φ : 𝓞 F) : F) * β := by
        rw [← hζ]; push_cast; ring
      have w728137 := w173307 w ((c * β : 𝓞 F) : F) (φ : F)
      rw [hrel] at w728137
      have hsub := w489629 w (s₀ : F) (((ζ - c * φ : 𝓞 F) : F) * β)
      rw [w173307] at hsub
      have hr := hc w
      have w814361 : 0 ≤ w (β : F) := by positivity
      have hs0 : 0 ≤ w (s₀ : F) := by positivity
      have w401770 : 0 ≤ w ((c * β : 𝓞 F) : F) := by positivity
      have w018247 : 0 ≤ w (φ : F) := by positivity
      have key : w ((c * β : 𝓞 F) : F) * w (φ : F) ≤ w (φ : F) * (w (s₀ : F) + w640820 F * w (β : F)) := by
        nlinarith [mul_le_mul_of_nonneg_right hr w814361]
      have w362322 : w ((c * β : 𝓞 F) : F) ≤ w (s₀ : F) + w640820 F * w (β : F) := by
        nlinarith
      have m1 : max 1 (house (s₀ : F)) ≤ max 1 (house (s₀ : F)) * max 1 (house (β : F)) :=
        le_mul_of_one_le_right (by positivity) hb1
      have w066881 : max 1 (house (β : F)) ≤ max 1 (house (s₀ : F)) * max 1 (house (β : F)) :=
        le_mul_of_one_le_left (by positivity) hs1
      have w894543 : w640820 F * w (β : F) ≤ w640820 F * (max 1 (house (s₀ : F)) * max 1 (house (β : F))) :=
        mul_le_mul_of_nonneg_left (hb.trans w066881) (by linarith)
      have w258653 : 1 ≤ max 1 (house (s₀ : F)) * max 1 (house (β : F)) := hs1.trans m1
      nlinarith
    have h := w987430 (by linarith) (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)) hM
    have e0 : Real.log (max 1 (house (s₀ : F)) * max 1 (house (β : F))) =
        Real.log (max 1 (house (s₀ : F))) + Real.log (max 1 (house (β : F))) :=
      Real.log_mul (by positivity) (by positivity)
    have e1 : w168457 β = Real.log (max 1 (house (β : F))) := rfl
    have e2 : w168457 s₀ = Real.log (max 1 (house (s₀ : F))) := rfl
    have w694113 : w422681 F = Real.log (3 * w640820 F) := rfl
    linarith

end w439130.w906888.w042895.v999155
