import P.M90629
import P.M43019

noncomputable section

namespace w439130.w633140

open w439130.V.w052580

theorem w780309 : w615998 := by
  intro L K _ _ _ X O hL
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun b => O.valuation (X.x b))
    Finset.univ_nonempty
  have w003287 : ∀ a ∈ X.w667821 b, a ∈ O := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      refine (O.valuation_le_one_iff _).1 ?_
      rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (X.x_ne b)))]
      exact hb i (Finset.mem_univ _)
    | algebraMap r => exact hL r
    | add y w _ _ hy hw => exact add_mem hy hw
    | mul y w _ _ hy hw => exact mul_mem hy hw
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ (v903378 O w003287).isPrime.ne_top
  refine ⟨b, ⟨M, hM.isPrime⟩, hM, fun y hy => ?_⟩
  exact w636671 O w003287
    (w727194 (show v903378 O w003287 ≤ ⟨M, hM.isPrime⟩ from hle) hy)

end w439130.w633140
