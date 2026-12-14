module
public import P.M44073

@[expose] public section

namespace w387988

open w351061

private lemma w994180 {ε K K' : ℝ} (h : w481361 ε K) (hK : K ≤ K') : w481361 ε K' := by
  intro a b c ha hb hab habc
  exact (h a b c ha hb hab habc).trans
    (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg (Nat.cast_nonneg _) _))

private lemma w043872 (hInt : w129370) (habc : w705132) {ε : ℝ}
    (hε : 0 < ε) : ∃ K : ℝ, 1 ≤ K ∧ w195706 ε K := by
  obtain ⟨K, hK⟩ := habc ε hε
  exact ⟨max K 1, le_max_right _ _, hInt ε _ (w994180 hK (le_max_left _ _))⟩

theorem w123359 (hInt : w129370) (w552858 : w884168)
    (w061334 : w487119) : w333261 := by
  intro habc
  refine w061334 fun ε hε hε' => ?_
  obtain ⟨K, hK, h⟩ := w043872 hInt habc hε
  exact ⟨K, w552858 ε K hε hε' hK h⟩

theorem w994681 (hInt : w129370) (w552858 : w261845)
    (w061334 : w635033) : w850666 := by
  intro habc
  refine w061334 fun ε hε hε' => ?_
  obtain ⟨K, hK, h⟩ := w043872 hInt habc hε
  exact ⟨K, w552858 ε K hε hε' hK h⟩

theorem w334324 (hInt : w129370) (w121660 : w261845)
    (w335322 : w880273) (w552858 : w147991) (w061334 : w615142) : w653154 := by
  intro habc
  refine w061334 fun ε hε hε' => ?_
  obtain ⟨K, hK, h⟩ := w043872 hInt habc hε
  exact ⟨K, w552858 ε K hε hε' hK w335322 (w121660 ε K hε hε' hK h)⟩

theorem w908999 (w319278 : w653154) (w712974 : w345409) :
    w402072 :=
  fun habc => w712974 (w319278 habc)

theorem w901478 (w319278 : w653154) (w674138 : w250011) :
    w705132 → w486342 :=
  fun habc => w674138 (w319278 habc)

end w387988
