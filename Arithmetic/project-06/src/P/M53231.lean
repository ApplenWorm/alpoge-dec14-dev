module
public import P.M70882

@[expose] public section

namespace w387988

open Matrix

variable {p : ℕ} [Fact p.Prime]

theorem w504946 (X Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    w624301 X Y = X 0 0 * Y 1 1 - X 0 1 * Y 1 0 - X 1 0 * Y 0 1 + X 1 1 * Y 0 0 := by
  unfold w624301
  rw [Matrix.adjugate_fin_two]
  simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem w378046 (X Y : Matrix (Fin 2) (Fin 2) (ZMod p)) : w624301 X Y = w624301 Y X := by
  rw [w504946, w504946]
  ring

theorem w131786 (X X' Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    w624301 (X + X') Y = w624301 X Y + w624301 X' Y := by
  simp only [w504946, Matrix.add_apply]
  ring

theorem w254509 (X Y Y' : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    w624301 X (Y + Y') = w624301 X Y + w624301 X Y' := by
  simp only [w504946, Matrix.add_apply]
  ring

theorem w665458 (c : ZMod p) (X Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    w624301 X (c • Y) = c * w624301 X Y := by
  simp only [w504946, Matrix.smul_apply, smul_eq_mul]
  ring

theorem w274369 (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : w624301 X 0 = 0 := by
  simp [w504946]

theorem w550076 {W : Matrix (Fin 2) (Fin 2) (ZMod p)} (hW : W ≠ 0) :
    ∃ Y, w624301 Y W ≠ 0 := by
  by_contra h
  simp only [not_exists, not_not] at h
  apply hW
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [w504946] using h !![0, 0; 0, 1]
  · simpa [w504946] using h !![0, 0; 1, 0]
  · simpa [w504946] using h !![0, 1; 0, 0]
  · simpa [w504946] using h !![1, 0; 0, 0]

theorem w645160 (W : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    ∑ Y, ZMod.stdAddChar (w624301 Y W) = if W = 0 then (p : ℂ) ^ 4 else 0 := by
  split_ifs with hW
  · subst hW
    simp only [w274369, AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
    change ((Fintype.card (Fin 2 → Fin 2 → ZMod p) : ℕ) : ℂ) = _
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast
    ring
  · have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    obtain ⟨Y₀, w896554⟩ := w550076 hW
    let f : Matrix (Fin 2) (Fin 2) (ZMod p) →+ ZMod p :=
      { toFun := fun Y => w624301 Y W
        map_zero' := by rw [w378046, w274369]
        map_add' := fun Y Y' => w131786 Y Y' W }
    have hψ : ZMod.stdAddChar.compAddMonoidHom f ≠ 1 := by
      intro h
      have h1 := congrArg (fun ψ : AddChar _ ℂ => ψ Y₀) h
      simp only [AddChar.compAddMonoidHom_apply, AddChar.one_apply] at h1
      rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at h1
      exact w896554 (ZMod.injective_stdAddChar h1)
    exact AddChar.sum_eq_zero_of_ne_one hψ

end w387988
