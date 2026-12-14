module
public import Q.M50374

@[expose] public section

namespace w933934
open Finset w552359
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Classical
noncomputable section

structure v479324 (W : Type) (z : ℕ) where
  s : ℕ
  A : ℕ
  S : ℕ
  enc : Fin z ↪ W
  hs : 1 ≤ s

variable {E W O : Type} [Field E] [Fintype W] [Inhabited W] [Inhabited O]
  {Λ Λ' ι α β X X' R R' N : Type} {z : ℕ} [hz : Fact (2 ≤ z)] {c c' : ℕ} {Γ : v479324 W z}

def v479324.v115716 (Γ : v479324 W z) (c : ℕ) := 2 ^ c * (Γ.S + z ^ c)
def v479324.up (Γ : v479324 W z) (c : ℕ) : v479324 W z :=
  ⟨2 ^ c * Γ.s, Γ.A + c, Γ.v115716 c, Γ.enc, Nat.mul_pos (by positivity) Γ.hs⟩
lemma v638756 (h : c ≤ c') : 2 ^ c ≤ 2 ^ c' := Nat.pow_le_pow_right two_pos h
lemma w813017 (h : c ≤ c') : Γ.v115716 c ≤ Γ.v115716 c' := Nat.mul_le_mul (v638756 h) (by have := w150855 (z := z) h; omega)
lemma w678616 : z ^ c ≤ Γ.v115716 c := le_trans (by omega) (Nat.le_mul_of_pos_left _ (by positivity))
lemma w977174 (n) : n * Γ.v115716 c ≤ Γ.v115716 (n + c) := by
  unfold v479324.v115716; rw [pow_add 2, mul_assoc]
  have := w150855 (z := z) (c.le_add_left n)
  gcongr; exact Nat.lt_two_pow_self.le
lemma w962835 {a b} (h : a ≤ Γ.v115716 c) (h' : b ≤ Γ.v115716 c') : a + b ≤ Γ.v115716 (2 + (c + c')) := by
  have := w813017 (Γ := Γ) (c.le_add_right c'); have := w813017 (Γ := Γ) (c'.le_add_left c)
  have := w977174 (Γ := Γ) (c := c + c') 2; omega

variable {T T' : X → (R → O → W) → (Λ → W) → E}

variable {ν : X → (R → O → W) → N}
instance : NeZero z := ⟨by have := hz.out; omega⟩

variable {w899274 : Type} [Fintype X] [Fintype X'] [Fintype R] [Fintype R'] [Fintype Λ] [Fintype Λ']

variable {val : (w899274 → O → W) → E} {w528174 : (w899274 ⊕ R → O → W) → (X → Λ → W) → E}

end
end w933934
