import P.M46223

set_option autoImplicit false
noncomputable section
namespace w581521.w933418

variable {p : ℕ} [Fact p.Prime] {v : v921748 p} {D : w063846} {C : D.v410370} {s : v088177}
def w335341 (𝒜 : ∀ M, Set (w289150 v C s M)) : Prop := ∀ L M, L ∣ 3 * M → M.Coprime p → ∀ b ∈ 𝒜 L, ∀ x' y E', b.w662836 x' y E' →
  ∃ a ∈ 𝒜 (3 * M), ∃ x η c, (∃ E, a.w662836 x y E) ∧ RingHom.comp x η = x' ∧ Over a b η c 1

end w581521.w933418
