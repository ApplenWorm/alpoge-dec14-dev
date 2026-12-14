import P.M09867

namespace w595962.v240081.w895648

open w242173.K w123946 w807688

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem w268335 (h : w421579 Ω) (a : V (Fin g)) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    v821038 4 Ω (4 • (a + w502884 l)) = ex (256 * sym a (w502884 l)) • v821038 4 Ω (4 • a) := by
  have e1 : 4 • w502884 l = w502884 (4 • l) := by
    ext i <;> simp [w502884]
  have e2 : ∀ x : V (Fin g), 4 • x = (4 : ℝ) • x := fun x => by
    rw [← Nat.cast_smul_eq_nsmul ℝ]; norm_num
  rw [smul_add, e1, h.w520184 (m := 4) (by decide) (4 • a) (4 • l), ← e1, e2 a, e2 (w502884 l),
    w767514, w314944]
  congr 2
  push_cast; ring

theorem w362970 (h : w421579 Ω) (b : w529675 (Fin g) 4) : w750543 Ω 256 fun a => v821038 4 Ω (4 • a) b := by
  obtain ⟨f, hf, e⟩ := h.w499379.v159054 h (v749107 b)
  refine ⟨fun z => f ((16 : ℂ) • z), by fun_prop, fun a => ?_⟩
  have w301197 : ((4 : ℕ) : ℝ) • (4 • a) = (16 : ℝ) • a := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; norm_num
  simp only [v821038]
  rw [w301197, e, Prod.smul_fst, w024670, w371225, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul]
  congr 2
  push_cast; ring

end w595962.v240081.w895648
