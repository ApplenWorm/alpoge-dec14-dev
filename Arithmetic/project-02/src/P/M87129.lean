import P.M62789

noncomputable section

namespace w439130.w893729.Loc

open Module w902588 Val
open scoped NNReal Classical

theorem w115606 : w080403 := by
  intro T hb h1 h2 h3 h4 L Ω F _ _ _ _ _ _ t₀ hB X b hg A hA hf η hη
  obtain ⟨S, M, E, μ, hM, hE, hμ⟩ := h1 L Ω F t₀ hB X b hg (η / 3) (by positivity)
  obtain ⟨S', M', P, p1, p2, w042049⟩ := h4 L Ω F t₀ hB hg X b S M hM E μ hE A hA hf
  have μ1 : ∀ n : ℕ, b.1 (μ ^ n) ≤ 1 := fun n => by
    rw [map_pow]
    exact pow_le_one' hE.small.2.le n
  refine ⟨S', M', P, μ ^ 3, p1, pow_ne_zero _ hE.small.1, μ1 3, ?_, p2, fun φ hφ g hg' => ?_⟩
  · rw [map_pow, w814998]
    push_cast
    linarith
  obtain ⟨f, f1, f2, w207706⟩ := h3 L Ω F t₀ hB hg X b S M hM hE.w093986 E hE.w755921 A hA (μ • φ)
    ((hb L Ω F t₀ hB X b S M hM.pre 2).2.2.1 (w872667 hE.small.2.le (w173369 ((w040462 ..).mp hφ).1)))
    (w042049 φ hφ) g hg'
  convert w952185 (w652686 (fun _ h => w173369 (Set.mem_union_left (v347419 A (v142819 X b.1 30)) h))
    (h2 L Ω F t₀ hB hg X b S M hM E μ hE f f1 f2))
    (w872667 (μ1 2) (w652686 (fun _ h => w173369 (Set.mem_union_right _ h)) w207706)) using 1
  simp only [Algebra.smul_def, map_pow]
  ring

end w439130.w893729.Loc
