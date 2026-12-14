module
public import P.M36851

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

private lemma w392209 (M : ℕ) (τ : Matrix (Fin 0) (Fin 0) ℂ) (z : Fin 0 → ℂ)
    (c : w935068 0 M) : w304546 M τ z c = 1 := by
  simp [w304546, tsum_fintype]

private lemma w260412 (M k : ℕ) (c : w935068 0 M) :
    w566588 M k c = 1 := by
  simp [w566588]

theorem w430893 : w091166 := by
  intro M hM φ k _ _ σ _ τ hτ
  refine ⟨τ, 1, hτ, ?_, fun P => ?_⟩
  · funext c
    simp [w667951, w392209, w260412]
  · simp only [w392209, w260412, mul_one, eval_map]
    have h : eval₂ (φ : ℂ →+* ℂ) (fun _ => (1 : ℂ)) P = φ (eval (fun _ => 1) P) := by
      rw [show φ (eval (fun _ => 1) P) = (φ : ℂ →+* ℂ) (eval (fun _ => 1) P) from rfl,
        eval₂_comp]
      simp [Function.comp_def]
    rw [h, map_eq_zero_iff _ φ.injective]

end w439130.w611278
