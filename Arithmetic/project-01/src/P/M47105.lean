import P.M92043
import P.M12919

namespace w595962.v240081.w695760

open w242173.K w123946 Matrix

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem w030019 {z : Fin g → ℂ} : z ∈ v610481 Ω ↔ ∃ l, w443008 Ω (w502884 l) = z := by
  have e : ∀ v : Fin g ⊕ Fin g → ℤ, fromCols Ω (1 : Matrix (Fin g) (Fin g) ℂ) *ᵥ (fun i => (v i : ℂ)) =
      w443008 Ω (w502884 (v ∘ Sum.inl, v ∘ Sum.inr)) := fun v => by
    funext i
    simp [w443008, w502884, w040329, mulVec, dotProduct, one_apply]
  exact ⟨fun ⟨v, w573381⟩ => ⟨_, (e v).symm.trans w573381⟩, fun ⟨l, hl⟩ => ⟨Sum.elim l.1 l.2, (e _).trans hl⟩⟩

theorem w601295 (b : w529675 (Fin g) 2) {l : w811617 (Fin g)} (hl : l ∈ w829584 (Fin g)) :
    ∃ z : ℤ, ((2 : ℕ) : ℚ) * w419095 (w837989 b) l = z := by
  obtain ⟨m, rfl⟩ := w441890.1 hl
  refine ⟨∑ i, ((b.1 i : ℕ) : ℤ) * m.2 i - ∑ i, ((b.2 i : ℕ) : ℤ) * m.1 i, ?_⟩
  simp only [w419095, w837989, w647555, dotProduct]
  push_cast
  rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> ring

theorem w497433 (w976298 : w421579 Ω) (b : w529675 (Fin g) 2) :
    w463289 Ω (w829584 (Fin g)) (2 ^ 2) (v412643 Ω 2 (w837989 b)) := by
  have := w040034 (w976298.w499379.v159054 w976298 (v382633 (w837989 b))) ((2 : ℕ) : ℝ)
  rw [mul_one, ← Nat.cast_pow] at this
  refine ⟨this, fun l hl => ?_⟩
  obtain ⟨z, hz⟩ := w601295 b hl
  rw [w517148 w976298 even_two hl, hz, w561525.w001669 (t := 0) z (by simp)]
  simp [ex]

theorem w340495 (w976298 : w421579 Ω) {y : V (Fin g)} (hy : ∀ l, y ≠ w502884 l) : ∃ F₁ F₂ : V (Fin g) → ℂ,
    w463289 Ω (w829584 (Fin g)) (2 ^ 2) F₁ ∧ w463289 Ω (w829584 (Fin g)) (2 ^ 2) F₂ ∧ F₁ 0 = 0 ∧ F₁ y ≠ 0 ∧
      F₂ 0 ≠ 0 := by
  classical
  have w321856 : ∀ a b, v412643 Ω 2 (w837989 b) a = v821038 2 Ω a b := fun a b => by rw [v412643, w485553]; rfl
  have E := w037338 w976298 even_two two_ne_zero
  obtain ⟨P, hP⟩ := w976298.w867373
  obtain ⟨b₀, hb₀⟩ : ∃ b₀, v821038 2 Ω 0 b₀ ≠ 0 := Function.ne_iff.1 (by
    rw [w976298.w176660]
    exact smul_ne_zero (w561525.w714227 _) (E.ne_zero _))
  obtain ⟨b, hb⟩ : ∃ b, v821038 2 Ω 0 b₀ * v821038 2 Ω y b - v821038 2 Ω 0 b * v821038 2 Ω y b₀ ≠ 0 := by
    by_contra! h
    have lin : v821038 2 Ω y = (v821038 2 Ω y b₀ / v821038 2 Ω 0 b₀) • v821038 2 Ω 0 := funext fun b' => by
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hb₀]
      linear_combination h b'
    rw [w976298.w176660, w976298.w176660, smul_smul, ← eq_inv_smul_iff₀ (w561525.w714227 _), smul_smul] at lin
    have mem := (E.fibre _ _).1 ⟨_, lin⟩
    rw [show w443008 Ω 0 = 0 by rw [← hP, map_zero], sub_zero] at mem
    obtain ⟨l, hl⟩ := w030019.1 mem
    rw [← hP] at hl
    exact hy l (P.injective hl).symm
  have m : ∀ b, v412643 Ω 2 (w837989 b) ∈ w168773 Ω (w829584 (Fin g)) (2 ^ 2) := w497433 w976298
  refine ⟨v821038 2 Ω 0 b₀ • v412643 Ω 2 (w837989 b) - v821038 2 Ω 0 b • v412643 Ω 2 (w837989 b₀), v412643 Ω 2 (w837989 b₀),
    Submodule.sub_mem _ (Submodule.smul_mem _ _ (m b)) (Submodule.smul_mem _ _ (m b₀)), m b₀, ?_, ?_, ?_⟩
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, w321856]
    ring
  · simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, w321856] using hb
  · rwa [w321856]

end w595962.v240081.w695760
