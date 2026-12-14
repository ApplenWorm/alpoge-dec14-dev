import P.M88889

noncomputable section
namespace w439130.w208215
open Classical w439130.w469703 w439130.w057554

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem w075925 (a : Fin 4 → F) (h : a 3 ≠ 0) (i j : Fin 4) :
    v132842 D (fun k => a k / a 3) i j = v132842 D a i j / a 3 ^ 2 := by
  simp only [v132842, Derivation.leibniz_div, smul_eq_mul]
  field_simp
  ring

theorem w397109 {a : Fin 4 → F} (s : w376741.w897359 D a) : w376741.w897359 D (fun k => a k / a 3) := by
  have h3 := s.ne 3
  refine ⟨?_, fun i => div_ne_zero (s.ne i) h3, ?_, fun i j hij => ?_⟩
  · simp only [div_pow]
    rw [← add_div, ← add_div, s.eq]
  · obtain ⟨w802905, w538570, w179563⟩ := s.off
    refine ⟨?_, ?_, ?_⟩
    · simp only [div_pow]; intro e; exact w802905 (by field_simp at e; linear_combination e)
    · simp only [div_pow]; intro e; exact w538570 (by field_simp at e; linear_combination e)
    · simp only [div_pow]; rw [← add_div]; exact div_ne_zero w179563 (pow_ne_zero _ h3)
  · rw [w075925 a h3]; exact div_ne_zero (s.w727026 i j hij) (pow_ne_zero _ h3)

theorem w680466 (a : Fin 4 → F) (z : K) (c : Fin 4 → K) (i j : Fin 4) :
    v132842 D (fun k => algebraMap K F (c k) * a k) i j = algebraMap K F (c i * c j) * v132842 D a i j := by
  simp only [v132842, Derivation.leibniz, Derivation.map_algebraMap, smul_eq_mul, map_mul]
  ring

end
end w439130.w208215
