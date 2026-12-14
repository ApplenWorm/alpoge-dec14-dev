import P.M30414

noncomputable section

namespace w439130.w893729.Val

open Module w902588 IntermediateField Polynomial
open scoped NNReal Classical

theorem w984480 : w723317 := by
  intro hRS w736504 hH w542852 hP k K _ _ _ _ X s b hb β η hη
  obtain ⟨p, hp, -⟩ := hP k β s b hb.inj
  have hsum : ∑ i, w398963 X (b i) η = 0 := (hRS k K X s b hb η hη).1
  have w147913 : 0 ≤ w482155 (v115716 β) X b 2 η :=
    (hH k K X s b hb (v115716 β) (fun a => (β a).2) (by simp [v115716]) (fun a a' => by simp [v115716]) 2 η hη 1).2.1
  refine ⟨fun π => if π.2 = p π.1 then
    (b π.1 - b π.2) * (∑ l with β (b l - b π.1) < β (b π.1 - b π.2), w398963 X (b l) η) else 0, ?_, ?_⟩
  · intro π
    dsimp only
    split_ifs with h
    · by_cases w713276 : π.1 = π.2
      · simpa [w713276] using w147913
      have hpos : (0 : ℝ) < β (b π.1 - b π.2) := by
        have : b π.1 - b π.2 ≠ 0 := sub_ne_zero.2 (fun e => w713276 (hb.inj e))
        exact_mod_cast (Valuation.pos_iff β).2 this
      have hd := (w542852 k K X s b hb β η hη (b π.1) _ hpos).1
      have hle : w648733 (v115716 β) X b 2 η (b π.1) (β (b π.1 - b π.2)) ≤ w482155 (v115716 β) X b 2 η :=
        le_ciSup (f := fun π : Fin s × Fin s => w648733 (v115716 β) X b 2 η (b π.1) (v115716 β (b π.1 - b π.2)))
          (Set.finite_range _).bddAbove π
      simp only [NNReal.coe_lt_coe] at hd
      rw [map_mul, NNReal.coe_mul, mul_comm]
      exact hd.trans hle
    · simpa using w147913
  · intro u
    rw [(w736504 k K X s b hb η hη).2.2.2 u, hp u _ hsum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases hi : b i - b (p i) = 0
    · have : i = p i := hb.inj (sub_eq_zero.1 hi)
      rw [← this]
      simp
    · simp only [v836415]
      rw [← mul_assoc, div_mul_cancel₀ _ hi]

end w439130.w893729.Val
