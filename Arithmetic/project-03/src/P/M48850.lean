module
public import P.M22149
public import P.M07797
public import P.M42319

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module w351061 Polynomial IntermediateField w563048.V w655421
open scoped Polynomial.Bivariate

namespace w439130.w250134

variable {hT : w177396} {s : w119141} {d : ℕ} {Ω ψ φ : Type}

theorem w084521.w884228 [Finite ψ] [Finite φ] (w887421 : w162056) (hs : s.w026923)
    (V : w084521 hT s d Ω) (c : w695717 s ψ φ) (hp : c.power = s.w441915)
    (hc : ∀ i, c.lines i = w433795.w467293 (c.w123202 i)) {δ : ℝ} (hδ : 0 < δ)
    (F : ∀ o, (V.C o).w993628 c (V.lam o) (δ * V.J o)) : ∃ ρ > (0 : ℝ), ∀ o, ρ * V.J o < (V.X o).size := by
  classical
  obtain ⟨t, ht⟩ := V.w844162 hs c hp hδ F
  have hg : (0 : ℝ) < (8 * s.σ.g - 8 : ℕ) := by
    have := s.σ.two_le
    exact_mod_cast (by omega : 0 < 8 * s.σ.g - 8)
  have hK : (0 : ℝ) < 32 * (8 * s.σ.g - 8 : ℕ) := by positivity
  obtain ⟨ρ₀, w150613, H⟩ := w577912.w875848 (F := fun o => (V.X o).F) (J := V.J) w887421 hT
    (fun o => (V.X o).finrank_eq) V.v207317 c t (fun o => (ht o).1) (div_pos hδ hK)
  set M : ℝ := max 1 (Real.log s.w894684) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have w931902 : 0 < M := lt_of_lt_of_le one_pos hM1
  refine ⟨ρ₀ / M, div_pos w150613 w931902, fun o => ?_⟩
  by_contra hlt'
  have hlt := not_lt.mp hlt'
  have w513829 : 1 ≤ V.J o := V.v207317 o
  have hsize : 1 ≤ (V.X o).size := (V.X o).w985024
  have w298106 : ρ₀ / M * V.J o ≤ ρ₀ * V.J o := by
    gcongr
    exact div_le_self w150613.le hM1
  have w463900 : Real.log s.w894684 ≤ ρ₀ * V.J o := by
    have h1 : 1 ≤ ρ₀ / M * V.J o := hsize.trans hlt
    have h2 : ρ₀ * V.J o = M * (ρ₀ / M * V.J o) := by field_simp
    rw [h2]
    calc Real.log s.w894684 ≤ M := le_max_right _ _
      _ = M * 1 := (mul_one M).symm
      _ ≤ M * (ρ₀ / M * V.J o) := by gcongr
  have hm := (ht o).2
  have hf := V.reduced o
  have w538962 := H o (fun v => .inr ((F o).w455634 v)) (fun w => (F o).w375968 w.maximalIdeal)
    (((V.X o).w582833.trans hlt).trans w298106)
    (fun w z hz => by
      have := hm.w791521 (F o) hc hf w.maximalIdeal z hz
      rwa [FinitePlace.mk_maximalIdeal] at this)
    (fun v z hz => (hm.w431518 (F o) hc hf v z hz).trans
      ((Real.le_exp_log _).trans (Real.exp_le_exp.mpr w463900)))
  rw [hm.w875112 (F o)] at w538962
  have w169087 := (F o).w464261
  have hd : (1 : ℝ) ≤ d := by
    rw [← (V.X o).finrank_eq]
    exact_mod_cast Module.finrank_pos
  have hnn : 0 ≤ δ * V.J o / (32 * (8 * s.σ.g - 8 : ℕ)) := by positivity
  have : δ / (32 * (8 * s.σ.g - 8 : ℕ)) * V.J o ≤ d * (Real.log (F o).q - 2 * Real.log (F o).U) := by
    calc δ / (32 * (8 * s.σ.g - 8 : ℕ)) * V.J o = δ * V.J o / (32 * (8 * s.σ.g - 8 : ℕ)) := by ring
      _ ≤ 1 * (δ * V.J o / (32 * (8 * s.σ.g - 8 : ℕ))) := (one_mul _).ge
      _ ≤ d * (Real.log (F o).q - 2 * Real.log (F o).U) := by gcongr
  linarith

end w439130.w250134
