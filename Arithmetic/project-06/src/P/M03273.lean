import P.M05927
import P.M16272
import P.M83746

noncomputable section
namespace w439130.w335420
open NumberField Module w439130.V w439130.V.w618655 w439130.V.w052580 w439130.v875870 w439130.v875870.w604267 w439130.w056610.w637777

namespace w692673

theorem w332822 (hL : w110534) (w552858 : v875870.w572412) (w886819 : w725322) (w241891 : w945519)
    (w990074 : w893318) (w819823 : w179014) (w133031 : w558349) (w577424 : v875870.w128115)
    (w472908 : w064737) (w319278 : w463130) (w013289 : w604267.w128115) {G₀ : ℕ → ℕ} {E : ℕ → ℕ → ℕ}
    (w381350 : w096485 G₀)
    (hE : w662566 (fun g n _ => E g n) fun g n d L => E g n * (d * (1 + Real.log d) ^ E g n + L)) :
    w405105 := by
  intro k _ _ V K A p Y W c hK hA hYW ε hε
  obtain ⟨g, hg⟩ := w539281.v983619 hL w552858 w886819 w241891 w990074 w819823 w133031 w577424 w472908 w319278 w013289 w381350
    (e := fun g _ => E g g) (err := fun g d L => E g g * (d * (1 + Real.log d) ^ E g g + L)) (fun g => hE g g)
    k V K A p Y W c hK hA hYW ε hε
  beta_reduce at hg
  generalize E g g = B at hg
  obtain ⟨Z, w512847, w051239⟩ := hg {B}
  refine ⟨B, Z, w512847, fun w988597 w053395 w369714 w271016 w194647 w403622 w108215 w993194 => ?_⟩
  obtain ⟨C, hC⟩ := w051239 w988597 w053395 w369714 w271016 w194647 w403622 w108215 w993194
  refine ⟨B * finrank ℚ k + max C 0, fun F _ _ _ P hP T j =>
    (hC F P hP (Finset.mem_singleton_self _) T j).trans ?_⟩
  have : FiniteDimensional k F := Module.Finite.of_restrictScalars_finite ℚ k F
  have hd : (finrank ℚ F : ℝ) = finrank ℚ k * finrank k F := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ k F).symm
  have h₁ : (0 : ℝ) < finrank ℚ k := by exact_mod_cast Module.finrank_pos
  have h₂ : (0 : ℝ) < finrank k F := by exact_mod_cast Module.finrank_pos
  have hu : 1 ≤ (1 + Real.log (finrank ℚ F)) ^ B :=
    one_le_pow₀ (le_add_of_nonneg_right (Real.log_natCast_nonneg _))
  have w262360 := div_nonneg (w441119 F) (Nat.cast_nonneg (α := ℝ) (finrank ℚ F))
  generalize (1 + Real.log (finrank ℚ F)) ^ B = u at hu ⊢
  have he : (B : ℝ) * (finrank ℚ F * u + Real.log |(discr F : ℝ)|) / finrank k F =
      B * finrank ℚ k * (u + Real.log |(discr F : ℝ)| / finrank ℚ F) := by
    rw [hd]
    field_simp
  have w906346 := (le_max_left C 0).trans (le_mul_of_one_le_right (le_max_right C 0) (le_add_of_le_of_nonneg hu w262360))
  rw [he, add_mul]
  linarith

end w692673

theorem w146695 : w692673 :=
  fun hL w552858 w886819 w241891 w990074 w819823 w133031 w577424 w472908 w319278 w013289 _ w381350 h =>
    w692673.w332822 hL w552858 w886819 w241891 w990074 w819823 w133031 w577424 w472908 w319278 w013289 (E := w323711) w381350 h

end w439130.w335420
