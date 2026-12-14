module
public import P.M46584
public import P.M58329
public import P.M99894
public import P.M45115
public import P.M16216
public import P.M75575
public import P.M88384
public import P.M64623
public import P.M02785
public import P.M44671
public import P.M73249

@[expose] public section

namespace w387988

open w351061 w439130.v262029.v131027
open scoped MatrixGroups

private lemma w835315 {p : ℕ} (a : Fin 2 → ZMod p) : ![a 0, 1 * a 1] = a := by
  ext i
  fin_cases i <;> simp

theorem w004997 : w249832 := by
  intro w171548 w623020 w272167 w601432 F _ _ W p n s k _ κ ρ ι τ μ e f ζ H x hΔ hp hT hS hW w245098 he hf hζ hσ hH
    hx
  classical
  have w277716 : w627435 :=
    w560788 w373758 w435933 w858308
      w362169 w299829 w065387 w104109
      w472871 w381243
  have hprim : IsPrimitiveRoot ζ p := w412279.w895940 ι ζ hζ
  refine w277716 w171548 w623020 w272167 w601432 F W p n s k κ ρ H ι τ μ f ζ hΔ hp hT hS hW w245098 hf hζ ?_ ?_
  · intro σ w445839
    obtain ⟨t, g, ht, hact, w107972⟩ := hσ σ
    obtain rfl : t = 1 := w412279.v173119 hprim (by rw [← ht, w445839])
    refine ⟨g, hH σ g fun a => ?_, w107972⟩
    rw [hact a, w835315]
  · intro h0
    apply hx
    have h1 : w547097 ρ H (w453003 κ τ) =
        w082244 ρ (Finset.univ.filter (· ∈ H)) (w453003 κ τ) := rfl
    rw [h1, h0]
    rfl

end w387988
