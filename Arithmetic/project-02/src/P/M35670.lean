import P.M16388
import P.M78892

namespace w439130.w893729

open NumberField IsDedekindDomain

def w894664 : Prop := ∃ (C : w285463 ℚ) (l : HeightOneSpectrum (𝓞 ℚ)), 3 ≤ C.w236986 ∧ v259673 C l ≠ 0 ∧
  w514118 C l ≤ 3 / 2 ∧ 3 ≤ w353121 C l

theorem w122520.w464261 (h : w927942) : w307667 → w894664 := by
  rintro ⟨C, l, h3, h1, h0, -⟩
  have h4 : 1 ≤ v259673 C l := le_iInf₂ fun ν hν => by
    exact_mod_cast Nat.pos_of_ne_zero fun e => h0 (e ▸ hν)
  refine ⟨C, l, h3, (zero_lt_one.trans_le h4).ne', ((h ℚ C l (by omega)).2.2 _ h1).trans ?_, ?_⟩
  · have : (3 : ℝ) ≤ C.w236986 := by exact_mod_cast h3
    rw [w159855, if_pos (by linarith)]
    norm_num
  · refine ENat.toNat_le_toNat (m := 3) (le_min ?_ (le_mul_of_one_le_right' h4))
      ((min_le_left _ _).trans_lt (ENat.coe_lt_top _)).ne
    exact_mod_cast (by omega : 3 ≤ 2 * C.w236986 - 2)

end w439130.w893729
