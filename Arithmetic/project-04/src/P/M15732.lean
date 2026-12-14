module
public import P.M09210

@[expose] public section

namespace w439130.v262029.v131027

open w387988 Real Matrix UpperHalfPlane
open scoped MatrixGroups ModularForm

namespace w796971

variable {p : ℕ} [Fact p.Prime]

theorem w893057 (x : Fin 3 → ZMod p) :
    ∏ i, w341795 (1 * 1 * x i ^ 2) = w341795 (x ⬝ᵥ x) := by
  unfold w341795
  rw [Fin.prod_univ_three, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 1
  simp only [dotProduct, Fin.sum_univ_three]
  ring

theorem w105079 (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (hρ : w106290 ρ)
    (φ : (Fin 3 → ZMod p) → ℂ) (x : Fin 3 → ZMod p) :
    w849359 ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) ModularGroup.T) φ x =
      w341795 (x ⬝ᵥ x) * φ x := by
  set g := SpecialLinearGroup.map (Int.castRingHom (ZMod p)) ModularGroup.T
  have w754179 : g 1 0 = 0 := by
    change (Int.castRingHom (ZMod p)).mapMatrix (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0
    simp [ModularGroup.coe_T]
  have w783849 : g 0 0 = 1 := by
    change (Int.castRingHom (ZMod p)).mapMatrix (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 1
    simp [ModularGroup.coe_T]
  have w254759 : g 0 1 = 1 := by
    change (Int.castRingHom (ZMod p)).mapMatrix (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 1
    simp [ModularGroup.coe_T]
  obtain ⟨c, hc, w566525⟩ := hρ.2.2.2 g w754179
  have hc1 : c = 1 := hc w783849
  have hentry : ∀ a b, ρ g a b = if b = a then w341795 (1 * 1 * a ^ 2) else 0 := by
    intro a b
    rw [w566525, hc1, w783849, w254759, one_mul, one_mul]
  unfold w849359
  rw [Finset.sum_eq_single x]
  · simp only [hentry, ite_true]
    rw [w893057]
  · intro y _ hy
    obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
      by_contra h
      exact hy (funext fun i => not_not.mp fun hi => h ⟨i, hi⟩)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hentry, hi]), zero_mul]
  · simp

end w796971

theorem w231006 : w700115 := by
  intro hT hS w720662 w105034 w266885 p n s k _ κ ρ hp hType w962825 hρ
  refine ⟨?_, w720662 p n s k κ hp hType w962825⟩
  obtain ⟨C, hC⟩ := hS p n s k κ ρ hp hType w962825 hρ
  have w769049 := w266885 p k ρ (fun x τ => w349535 κ s τ x) C ?_ ?_ ?_
  · intro γ τ x
    exact w769049 γ x τ
  · obtain ⟨x, τ, hx⟩ := w105034 p n κ hp hType.1 w962825
    refine ⟨x, τ, ?_⟩
    exact mul_ne_zero hx (pow_ne_zero _ (ModularForm.eta_ne_zero τ.2))
  · intro x τ
    rw [hT p n s k κ hp hType w962825 τ x, w796971.w105079 ρ hρ]
  · intro x τ
    exact hC τ x

end w439130.v262029.v131027
