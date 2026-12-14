import P.M49963
import P.M76739

noncomputable section

namespace w439130.w893729.w657597

open Module w902588 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem w089606 : w567980 := by
  intro hB hS hE L Ω K _ _ _ _ _ t x ht hx Y _ _ Λ ν U hI hpos
  obtain ⟨hA, hIn⟩ := hI
  have hM := hB.2.mean L Ω t ht
  have hD := hB.2.degree L Ω t ht Y Y Y
  have hr : finrank Ω U ≠ 0 := by
    intro h0
    have w573381 : ∀ b : w267866 L t, w907786 Ω (ν b) (v929462 U) = 1 := by
      intro b
      have : IsEmpty (Fin (finrank Ω U)) := by rw [h0]; infer_instance
      simp [w907786]
    have h1 : w180682 ν U = 0 := by
      simp only [w180682, w573381, w094607]
      exact hM.w327158.v665726
    linarith
  have w713276 : U ≠ ⊥ := by
    rintro rfl
    exact hr (finrank_bot Ω Y)
  have w967578 : (0 : ℝ) < finrank Ω U := by exact_mod_cast Nat.pos_of_ne_zero hr
  have hq : 0 < w180682 ν U / finrank Ω U := div_pos hpos w967578
  obtain ⟨v, hvU, w961853, w624778⟩ := hD.small ν U (w180682 ν U / finrank Ω U / 2) hA w713276 (by linarith)
  obtain ⟨w983679, -⟩ := hD.line ν U v hA hvU w961853
  obtain ⟨a, ha0, hab⟩ :=
    hS L Ω t ht (fun b => w553964 (ν b v)) w983679 (by unfold w525959 at w624778; linarith)
  refine ⟨a • v, smul_ne_zero ha0 w961853, fun V hV => ?_⟩
  obtain ⟨b, hb⟩ := hE L Ω t ht (V.comap (algebraMap Ω K)) (fun c => hV c)
  refine hIn b V (fun c hc => hb c hc) (a • v) (U.smul_mem a hvU) ?_
  rw [w586524 (hA.1 b) a hvU]
  have key : 0 ≤ w553964 (b.1 a) + w553964 (ν b v) := hab b
  by_cases h0 : ν b v = 0
  · simp [h0]
  have ha' : b.1 a ≠ 0 := (Valuation.ne_zero_iff _).2 ha0
  rw [← w309752 ha' h0] at key
  rw [← not_lt]
  intro hlt
  have : 0 < Real.log ((b.1 a * ν b v : ℝ≥0) : ℝ) := Real.log_pos (by exact_mod_cast hlt)
  simp only [w553964] at key
  linarith

end w439130.w893729.w657597
