module
public import P.M54019
public import P.M94570
import P.M56140

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial w607049
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

@[reducible] def w473788.w387973 (ω : w473788 ρ) :
    w352902 fun _ : Unit => (1 : MvPolynomial (Fin (r + 1)) k) where
  M := ω.M
  g := ω.g
  c := ω.c
  homogeneous := ω.homogeneous
  glue _ _ _ _ _ h := absurd (h.2 ()).1 (by simp)
  w611696 _ _ _ _ _ h := absurd (h.2 ()).1 (by simp)

theorem w605312.w387973 {g : ℕ} [NumberField k] {θ : k} [Fintype ι] {ω : w473788 ρ}
    (h : w605312 g θ ρ ω) : w607049.w605312 g θ _ ω.w387973 := by
  obtain ⟨h1, h2, -, h4, h5, w911673, -, w376869⟩ := h
  refine ⟨h1, h2, ?_, h4, h5, w911673, fun _ => ⟨1, w439130.V.w618655.w002415 g, map_one _⟩, w376869⟩
  simp only [Fintype.card_unit]
  omega

def w321453 (G : ℕ → ℕ) (m : ℕ) : ℕ := 4 * (m + 1) ^ 3 * (w618655.w742150 G m + 1)

end w387988.w430892
