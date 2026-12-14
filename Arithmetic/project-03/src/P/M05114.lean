import P.M68155
import P.M19976
import P.M24128
import P.M38986

namespace w439130.w611278

open w595962 Module NumberField

theorem w921252 : w136858 := by
  intro g M hM hd
  have hL : w493923 g ∣ M := (dvd_mul_right _ _).trans hd
  have h₄ : 4 ∣ M :=
    (Dvd.dvd.mul_right (pow_dvd_pow 2 (show 2 ≤ g + 4 by omega)) _).trans hL
  obtain ⟨δ, hδ⟩ := w981283 hM (Nat.le_of_dvd hM hL) h₄
  refine ⟨w872784 hM.ne' hd,
    fun τ h L _ _ i y hy hζ _ F _ _ ρ hρ s τ' σ ε h' hε ker k ⟨c, hc⟩ => ?_⟩
  exact w019208 hM h hρ (w872784 hM.ne' hd τ h L i y hy hζ).1
    (w707701 hM (even_iff_two_dvd.2 (.trans (by decide) h₄))
      (hδ τ h L i y hy F ρ hρ) h' hε ker hc)

theorem w891947 (g : ℕ) : 0 < w001898 g := by
  unfold w001898 w493923 w586307
  positivity

theorem w463523 {g M : ℕ} (hM : 0 < M) (hd : w001898 g ∣ M)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) (L : Type) [Field L] [NumberField L]
    (i : L →+* ℂ) (y : w935068 g M → L) (hy : w046480 i (w667951 M τ) y)
    (hζ : ∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) : w211016 L i τ M :=
  ((w921252 g M hM hd).1 τ hτ L i y hy hζ).1

theorem w023044 {g M : ℕ} (hM : 0 < M) (hd : w001898 g ∣ M) :
    w073470 g M hM :=
  (w921252 g M hM hd).2

def w540888 : Prop :=
  ∀ (g : ℕ) (ε : ℝ), 0 < ε → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → ∀ d : ℕ,
    ∃ C : ℝ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : w935068 g M → L),
      finrank ℚ L = d → w046480 i (w667951 M τ) y →
      (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F),
        w099430 L i τ M F ρ → ∀ m : w219925 L (w508860 hM ρ) g, m.v703907 →
          m.w309385 ≤ (((g + ε) * Real.log |(discr L : ℝ)| + C : ℝ) : EReal)

theorem w758618 (h : w792947) :
    w540888 := by
  intro g ε hε
  obtain ⟨M₀, w140021, hM⟩ := h g ε hε
  refine ⟨M₀ * w001898 g, Nat.mul_pos w140021 (w891947 g), fun M hM' hd d => ?_⟩
  obtain ⟨C, hC⟩ := hM M hM' ((dvd_mul_right _ _).trans hd) d
  exact ⟨C, fun τ hτ L _ _ i y w795580 hy hζ F _ _ ρ hρ m hm =>
    hC τ hτ L i y w795580 hy hζ
      (w463523 hM' ((dvd_mul_left _ _).trans hd) hτ L i y hy hζ)
      F ρ hρ m hm⟩


theorem w967023 : w630291 :=
  fun g => ⟨w001898 g, w891947 g, fun _ hM hd _ hτ L _ _ i y hy hζ =>
    (w463523 hM hd hτ L i y hy hζ).ge⟩

end w439130.w611278

