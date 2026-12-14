import P.M14858
import P.M44677

noncomputable section

namespace w439130.w902588.w526801

open Module Finset
open scoped NNReal Classical

theorem w099735 : w297157 := by
  intro hA L Ω V _ _ _ _ _ t hb ν W f ψ hν hf hψ hle
  have w250711 := hA.mean L Ω t hb
  have hon : ∀ b : w267866 L t, w430315 b.1 (fun c : Ω => b.1 c) (fun _ : Fin 1 => (1 : Ω)) := fun b a => by simp
  have w217862 : Submodule.span Ω (Set.range fun _ : Fin 1 => (1 : Ω)) = ⊤ := by simp
  have w437290 : w092911 (fun (b : w267866 L t) (c : Ω) => b.1 c) ⊤ :=
    ⟨fun b => ⟨1, _, w217862, hon b⟩, v752461.v906890, 1, _, w217862, fun γ b b' h a => by simpa using h (a 0),
      1, one_ne_zero, fun b _ => hon b⟩
  have hl : (fun b => w553964 ⟨Real.exp (ψ b), (Real.exp_pos _).le⟩) = (-1 : ℝ) • ψ := by
    funext b
    change -Real.log (Real.exp (ψ b)) = -1 * ψ b
    rw [Real.log_exp, neg_one_mul]
  have h := (hA.degree L Ω t hb V Ω Ω).map_le ν (fun b c => b.1 c) f W
    (fun b => ⟨Real.exp (ψ b), (Real.exp_pos _).le⟩) hν (hf ▸ w437290) (fun b => Real.exp_pos _)
    (hl ▸ w250711.map₂ (fun u _ => -1 * u) ψ ψ (by simp) hψ hψ) fun b v w573381 => hle b v w573381
  have h1 := ((hA.degree L Ω t hb Ω Ω Ω).line _ ⊤ 1 w437290 trivial one_ne_zero).2
  have h2 : w525959 (fun (b : w267866 L t) (c : Ω) => b.1 c) 1 = 0 := (w250711.product 1 one_ne_zero).2
  rw [show (Ω ∙ (1 : Ω)) = ⊤ by simp, h2] at h1
  rw [hf, h1, hl, w250711.w327158.smul _ _ hψ] at h
  simp only [finrank_top, finrank_self, Nat.cast_one] at h
  linarith

end w439130.w902588.w526801
