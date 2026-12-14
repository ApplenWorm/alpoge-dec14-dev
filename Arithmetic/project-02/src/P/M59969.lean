import P.M70914
import P.M13587

namespace w439130.w902588.v878938

open Module TensorProduct
open scoped NNReal Classical

theorem w956039 : w712155 := by
  intro hC hSt hK w962639 w886360 w807590 w630093 k F _ _ _ _ X hg Q w087720 Δ hΔ
  have gen : ∀ (o : w877358 k F) (m : ℤ) (i : ℕ), m ≤ 4 * w236986 k F - 4 →
      ∀ s ∈ box (w169090 k (.single o m)) (w169090 k (.single o m)) ⊓ w684590 X.D i, s ≠ 0 → Δ.v121985 (Q.ι s) = i →
        Q.v810589 Δ 12 12 i := by
    intro o m i hm s hs hs0 w472461 P'
    rcases Q.w683356 P' with ⟨P, hP⟩ | w248070
    · obtain ⟨s', hs', w713276, he⟩ :=
        w807590 k F X hg Q (.single o m) i (by rw [w221478]; exact hm) s hs hs0 P' P hP
      obtain ⟨hKP, hnm, -⟩ := (hK k F X hg Q).1 P' P hP
      have w399736 : Δ ≠ P' := fun h => hnm (h ▸ hΔ.1)
      refine ⟨s', hs', w713276, ?_⟩
      simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.neg_apply, Finsupp.single_apply, if_neg w399736,
        hKP, smul_eq_mul, neg_zero, add_zero]
      exact he
    · obtain ⟨-, h2, h3⟩ := w630093 k F X hg Q w087720 Δ hΔ o m i hm s hs hs0 P' w248070
      have hK0 := ((hK k F X hg Q).2 P' w248070).1
      by_cases w399736 : P' = Δ
      · obtain ⟨s', hs', w713276, he⟩ := h2
        refine ⟨s', hs', w713276, ?_⟩
        rw [w399736] at he hK0 ⊢
        simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.neg_apply, Finsupp.single_eq_same, hK0,
          smul_zero, zero_add, he, w472461]
        ring
      · obtain ⟨s', hs', w713276, he⟩ := h3 w399736
        refine ⟨s', hs', w713276, ?_⟩
        simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.neg_apply, Finsupp.single_apply,
          if_neg (Ne.symm w399736), hK0, smul_zero, neg_zero, add_zero, he]
  obtain ⟨o⟩ : Nonempty (w877358 k F) := by
    have := hC.w807625 k F
    exact inferInstance
  have w637900 : Q.ι ((1 : F) ⊗ₜ[k] (1 : F)) = 1 := by
    rw [v398232.w457691, map_one, map_one, map_one, one_mul]
  have h1 : (1 : F) ∈ w169090 k (.single o 0) := by
    rw [Finsupp.single_zero]
    simpa using w990532 hC.w335429 hC.w041664 (F := F) (1 : k)
  have hne1 : (1 : F) ⊗ₜ[k] (1 : F) ≠ 0 := fun h => by
    have := congrArg Q.ι h
    rw [w637900, map_zero] at this
    exact one_ne_zero this
  refine ⟨gen o 0 0 (by omega) _ (Submodule.mem_inf.2 ⟨w343672 h1 h1, by rw [w921236]; trivial⟩) hne1
    (by rw [w637900, Δ.v976526 hC.w633397]; rfl), fun j hj => ?_⟩
  obtain ⟨s, hs, hs0⟩ := hSt k F X j (.single o (4 * w236986 k F - 4)) hj (by rw [w221478])
  have hinj := (w962639 k F X hg Q).1
  have w886568 : Q.ι s ≠ 0 := fun h => hs0 (hinj (by rw [h, map_zero]))
  have w307406 := ((w886360 k F X hg Q Δ hΔ j).1 s).1 (Submodule.mem_inf.1 hs).2
  have hj0 : (j : ℤ) ≤ Δ.v121985 (Q.ι s) := (Δ.w428718 w886568).1 w307406
  obtain ⟨⟨h0, w911673⟩, -, -⟩ := w630093 k F X hg Q w087720 Δ hΔ o (4 * w236986 k F - 4) j le_rfl s hs hs0 Δ hΔ.1
  have w095346 : ((Δ.v121985 (Q.ι s)).toNat : ℤ) = Δ.v121985 (Q.ι s) := Int.toNat_of_nonneg h0
  refine ⟨(Δ.v121985 (Q.ι s)).toNat, by omega, by omega, gen o _ _ le_rfl s
    (Submodule.mem_inf.2 ⟨(Submodule.mem_inf.1 hs).1, ((w886360 k F X hg Q Δ hΔ _).1 s).2 (Or.inr w095346.le)⟩) hs0
    w095346.symm⟩

end w439130.w902588.v878938
