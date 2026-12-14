module
public import P.M87273

@[expose] public section

namespace w439130.V.w121505.v126221

namespace w625484

theorem w456436 {a A : ℕ} (hA : w353121 a 3 ≤ A) : w353121 a 1 + 3 ≤ A := by
  have hc : 1000 ≤ w353121 a 1 := by
    unfold w353121
    simp only [pow_one]
    omega
  have h3 : w353121 a 3 = w353121 a 1 ^ 3 := by
    unfold w353121
    rw [pow_one]
  have w570746 : w353121 a 1 + 3 ≤ w353121 a 1 ^ 3 := by
    rw [show w353121 a 1 ^ 3 = w353121 a 1 * w353121 a 1 * w353121 a 1 by ring]
    nlinarith [Nat.mul_le_mul hc hc]
  omega

theorem w559671 {a A L : ℕ} (hA : 1 ≤ A) :
    ∀ i, L ≤ v538031 a A L i ∧ v538031 a A L i ≤ v538031 a A L (i + 1) := by
  intro i
  have step : ∀ j, v538031 a A L j ≤ v538031 a A L (j + 1) := by
    intro j
    show v538031 a A L j ≤ A * (v538031 a A L j + w353121 a 1) + 2
    nlinarith
  refine ⟨?_, step i⟩
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact ih.trans (step i)

theorem w495240 {a A L : ℕ} (hA : w353121 a 3 ≤ A) (hL : 0 < L) :
    ∀ i, v538031 a A L i + w353121 a 1 ≤ A ^ (2 * i + 1) * L := by
  have h3 := w456436 hA
  intro i
  induction i with
  | zero =>
    show L + w353121 a 1 ≤ A ^ (2 * 0 + 1) * L
    rw [show 2 * 0 + 1 = 1 from rfl, pow_one]
    nlinarith
  | succ i ih =>
    show A * (v538031 a A L i + w353121 a 1) + 2 + w353121 a 1 ≤ A ^ (2 * (i + 1) + 1) * L
    have hB : 1 ≤ A ^ (2 * i + 2) * L :=
      Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (pow_ne_zero _ (by omega)) (by omega))
    have e1 : A * (A ^ (2 * i + 1) * L) = A ^ (2 * i + 2) * L := by ring
    have e2 : A ^ (2 * (i + 1) + 1) * L = A * (A ^ (2 * i + 2) * L) := by ring
    have hmul : A * (v538031 a A L i + w353121 a 1) ≤ A * (A ^ (2 * i + 1) * L) :=
      Nat.mul_le_mul_left A ih
    rw [e2]
    rw [e1] at hmul
    nlinarith

end w625484

theorem w128037 : w625484 := by
  intro a A L i hA hL
  have h1 : 1 ≤ A := by have := w625484.w456436 hA; omega
  exact ⟨(w625484.w559671 h1 i).1, (w625484.w559671 h1 i).2, w625484.w495240 hA hL i⟩

end w439130.V.w121505.v126221
