import P.M30886
import P.M56355

noncomputable section
namespace w439130.w078010
open MvPolynomial NumberField w439130.V w439130.w966260.v542217 v896959 w439130.w906888 w439130.w906888.w487073
open w439130.V.w618655 (v992012)

theorem w002230 (w727006 : w155274) (cancel : w668615) {G : ℕ → ℕ}
    (bound : w618655.v477383.w709533 G) {γ α β : Type} (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) {g B : ℕ} (hden : v992012 g den) (hB : 1 ≤ B) {F : Type}
        [Field F]
    [NumberField F] {ρ J : ℝ} {c : γ → 𝓞 F} {z : α ⊕ β → 𝓞 F} {τ : α ⊕ β → ℝ} {M : 𝓞 F}
    (hP : w505932 den num g B ρ J c z τ M) (w401770 : 0 < ρ) (hρ : ρ ≤ 1 / 2) :
    1 ≤ J ∧ 1 ≤ ρ * J ∧ w168457 (w021680 c (z ∘ Sum.inl) den) ≤ G g * ((g + 1) * J) ∧
      ∃ a : 𝓞 F, w168457 a ≤ J + 2 ∧ J ≤ w370835 (1 + a * w021680 c (z ∘ Sum.inl) den) ∧
        w168457 (1 + a * w021680 c (z ∘ Sum.inl) den) ≤ (G g * (g + 1) + 4) * J := by
  obtain ⟨hfE, w862524⟩ := w727006 F
  have hl := w439130.V.v801307.w692435 F
  have w527309 : 1 ≤ w697787 F := hfE ▸ (w862524 1).1
  have w454577 : w697787 F ≤ ρ * J := by rw [← hfE]; exact ((w862524 1).2.2 B hB).trans hP.w630835
  have w632629 : 0 < J := pos_of_mul_pos_right (by linarith) w401770.le
  have w347347 : ρ * J ≤ J / 2 := by nlinarith
  have w285646 : 1 ≤ ρ * J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have w605446 : J ≤ (g + 1) * J := by nlinarith
  have w564648 : (g : ℝ) * J ≤ (g + 1) * J := by nlinarith
  have w348618 : w168457 (w021680 c (z ∘ Sum.inl) den) ≤ G g * ((g + 1) * J) :=
    ((bound γ α den g hden).2 F c ((g + 1) * J) (hJ1.trans w605446)
      (fun j => (hP.small j).trans (by linarith))).2 (z ∘ Sum.inl) fun l =>
        ((hP.size (.inl l)).1.trans
          (mul_le_mul_of_nonneg_right (hP.size (.inl l)).2 w632629.le)).trans w564648
  refine ⟨hJ1, w285646, w348618, ?_⟩
  obtain ⟨a, ha, hU⟩ := cancel F (w021680 c (z ∘ Sum.inl) den) (J + 1) hP.w330723 (by linarith)
  refine ⟨a, by linarith, by linarith, ?_⟩
  have h1 := (hl.2 1 (a * w021680 c (z ∘ Sum.inl) den)).2.1
  rw [w439130.v262029.w487073.w836271.w975306.w555382 w439130.V.v801307.w692435,
    max_eq_right (hl.2 _ 0).2.2.2.1] at h1
  have h2 := (hl.2 a (w021680 c (z ∘ Sum.inl) den)).1
  have h4 : ((G g : ℝ) * (g + 1) + 4) * J = G g * ((g + 1) * J) + 4 * J := by ring
  linarith

end w439130.w078010
