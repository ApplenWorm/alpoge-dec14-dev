module
public import P.M29757

@[expose] public section

namespace w387988

open w351061

private theorem w891205 {K : ℝ} (hK : w511976 K) {x y : ℕ}
    (hx : 0 < x) (hxy : x < y) (h : ∀ i ≤ ⌈K ^ 2⌉₊ + 2, w856042 (x + i) = w856042 (y + i)) :
    False := by
  have hy := hK (x + ⌈K ^ 2⌉₊) (y + ⌈K ^ 2⌉₊) (by omega) (by omega) fun i hi => by
    rw [add_assoc, add_assoc]
    exact h _ (by omega)
  have hceil := Nat.le_ceil (K ^ 2)
  have hy0 : (0 : ℝ) < y := by exact_mod_cast hx.trans hxy
  push_cast at hy
  linarith

theorem w028109 : w201659 := by
  rintro ⟨K, hK⟩
  refine ⟨⌈K ^ 2⌉₊ + 2, fun x y hx hy h => ?_⟩
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact (w891205 hK hx hlt h).elim
  · rfl
  · exact (w891205 hK hy hgt fun i hi => (h i hi).symm).elim

end w387988
