module
public import P.M88599

@[expose] public section

namespace w387988

open UpperHalfPlane ModularGroup
open scoped MatrixGroups

def w270725 (c : ℕ) : Finset SL(2, ℤ) :=
  if c = 0 then {1, -1, S * T, -(S * T), T⁻¹ * S, -(T⁻¹ * S)} else {1, -1, S, -S}

theorem w362515 : w130661 0 = UpperHalfPlane.ρ := by
  apply UpperHalfPlane.ext
  simp [w130661, UpperHalfPlane.ρ, Complex.ext_iff]

theorem w976367 (c : ℕ) (U : SL(2, ℤ)) :
    U • w130661 c = w130661 c ↔ U ∈ w270725 c := by
  by_cases hc : c = 0
  · subst hc
    rw [w362515]
    simp only [w270725, ↓reduceIte]
    exact ModularGroup.stabilizer_ρ
  · have h : w130661 c = UpperHalfPlane.I := by simp [w130661, hc]
    rw [h]
    simp only [w270725, hc, ↓reduceIte]
    exact ModularGroup.stabilizer_I

theorem w542371 (c : ℕ) : (w270725 c).card ≤ 6 := by
  unfold w270725
  split_ifs
  · exact Finset.card_le_six
  · exact Finset.card_le_four.trans (by norm_num)

theorem w351488 (c : ℕ) : 1 ∈ w270725 c := by
  unfold w270725
  split_ifs <;> simp

end w387988
