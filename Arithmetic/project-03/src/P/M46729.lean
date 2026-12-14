module
public import P.M49663
public import P.M89177
public import P.M87857

@[expose] public section

namespace w439130.w250134
open w439130.V.w618655

theorem w593574 {G : ℕ → ℕ} (h : w436634 G) {g : ℕ} (hg : 2 ≤ g) (d : ℕ) :
    w702303 g d (w126701^[15] G (g + d) : ℕ) := by
  rw [show 15 = 6 + 9 from rfl, Function.iterate_add_apply]
  exact w993395 (h.1.w812168 9) (w973216 h w319038) hg d

theorem w405540 {G : ℕ → ℕ} (hG : Computable G) (h : w436634 G) :
    ∃ A : ℕ → ℕ → ℕ, Computable₂ A ∧ ∀ g d, 2 ≤ g → w702303 g d (A g d) :=
  ⟨fun g d => w126701^[15] G (g + d), (w329724 hG 15).comp Primrec.nat_add.to_comp,
    fun _ d hg => w593574 h hg d⟩

end w439130.w250134
