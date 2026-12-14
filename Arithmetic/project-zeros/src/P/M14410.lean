module

public import P.M44821
public import P.M15822
public import P.M74942

@[expose] public section

noncomputable section

namespace w920300.w196431

open w357961 w357961.w903466 w357961.w080701 w883580.Field w920300.w196431.v556251
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : v166225 L} {p : v921748 L} {ι : Type}
  {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0} {ρ o : ℝ}

namespace v232698

theorem drop (U : v232698 h p ℓ A ρ o) {γ : ℝ}
    (hγ : 2 * (U.r' + 1) * √(U.e + 2 * U.κ) + U.κ + U.r' * √(2 * (U.e + U.κ)) +
      A * U.θ * (10 * ρ + 5 * U.θ) ≤ A * γ) :
    ∀ y u : h.W.M.F, (y, u) ∈ w038703 h.toExt ℓ o → ∀ z w : h.W.M.F, v721114 h.toExt ρ z →
      v721114 h.toExt ρ w → w355524 h.toExt {u} {z, w} →
        |U.s.v963957.b z (U.s.v963957.v885041 (A • (u ⊞₂ w))) - U.s.v963957.b z (U.s.v963957.v885041 (A • w))| ≤ A * γ := by
  intro y u w003997 z w hz hw hap
  obtain ⟨i, u₁, z₁, w₁, J, w513829, hzJ, w976717, hu₁, hz₁, hw₁, hnz, w653346, hdu, w247376, heq⟩ :=
    w559557.w484661 U w003997 hz hw hap
  obtain ⟨z₂, w863834, w865669, w324409, w441784⟩ := w866923 h.toExt hz₁ hzJ U.w890118
  obtain ⟨w₂, w881885, w308514, w685846, w959680⟩ := w866923 h.toExt hw₁ w976717 U.w890118
  have hρ : 0 ≤ ρ := (w903466.w603083 _).trans hnz
  have hθ : 0 ≤ U.θ := U.w890118.le
  have hA : (1 : ℝ) ≤ A := by exact_mod_cast U.w904357
  have w010422 := U.w349825
  have hmono : ρ + U.θ ≤ A * (ρ + U.θ) := le_mul_of_one_le_left (by linarith) hA
  have w841157 : w225675 z₂ ≤ ρ + U.θ := by
    have := dist_triangle z₂ z₁ 0
    rw [dist_comm] at w441784
    change dist z₁ 0 ≤ ρ at hnz
    change dist z₂ 0 ≤ ρ + U.θ
    linarith
  have w220078 : w225675 w₂ ≤ ρ + U.θ := by
    have := dist_triangle w₂ w₁ 0
    rw [dist_comm] at w959680
    change dist w₁ 0 ≤ ρ at w653346
    change dist w₂ 0 ≤ ρ + U.θ
    linarith
  have w798300 : z₂ ∈ w094200 h.toExt U.r' := ⟨w863834, w865669, by linarith, J, w513829, w324409⟩
  have w615072 : A • w₂ ∈ w094200 h.toExt U.r' := by
    obtain ⟨a, ha⟩ := w308514
    refine ⟨w907395.w721383 w881885 A, ⟨A * a, ha.smul A⟩, ?_, J, w513829, w559557.w592838 A w685846⟩
    rw [w903466.w889675]
    exact (mul_le_mul_of_nonneg_left w220078 A.2).trans w010422
  have w407711 : w106374 ((w590413 h.toExt).φ (U.w336998 i).2) := by
    obtain ⟨w776505, -⟩ := U.w439389
    have h0 : w106374 (A • (w590413 h.toExt).φ (U.w336998 i).2) := (w776505 _ (U.mem i).2.1).1
    unfold w106374 at h0 ⊢
    rw [w560912.w064075] at h0
    exact (mul_eq_zero.1 h0).resolve_left (ne_of_gt (show (0 : ℝ) < A by linarith))
  have key := w559557.w104453 (v640539.w435195 (h.w683382 p)) U.s.w296547 U.w050415 U.w439389 U.adm
    (U.mem i).2.1 w407711 hu₁ hz₁ hw₁ w798300 w881885 w615072 hdu w441784 w959680 w247376 hnz w653346 U.w174030 U.w963999
  rw [heq]
  have w855606 : A * U.θ * (6 * ρ + 4 * U.θ) ≤ A * U.θ * (10 * ρ + 5 * U.θ) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg A.2 hθ)
  linarith

end v232698

end w920300.w196431
