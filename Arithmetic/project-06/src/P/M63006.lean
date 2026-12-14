module
public import Mathlib

@[expose] public section

namespace w387988

open Matrix

private theorem w982630 {p : ℕ} [Fact p.Prime]
    {A : Matrix (Fin 2) (Fin 2) (ZMod p)} (hA : A ≠ 0) :
    (Finset.univ.filter fun v : Fin 2 → ZMod p => A.mulVec v = 0).card ≤ p := by
  obtain ⟨i, j, hij⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hA (Matrix.ext hc)
  obtain ⟨k, hkj⟩ : ∃ k : Fin 2, k ≠ j := ⟨j + 1, by fin_cases j <;> decide⟩
  have w579418 : ∀ u : Fin 2 → ZMod p, A.mulVec u = 0 → u k = 0 → u = 0 := by
    intro u hu hk
    have hi := congrFun hu i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at hi
    funext l
    fin_cases j <;> fin_cases k <;> fin_cases l <;> simp_all
  calc (Finset.univ.filter fun v : Fin 2 → ZMod p => A.mulVec v = 0).card
      ≤ (Finset.univ : Finset (ZMod p)).card := by
        refine Finset.card_le_card_of_injOn (fun v => v k) (fun _ _ => Finset.mem_univ _) ?_
        intro v w573381 w hw hvw
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at w573381 hw
        have := w579418 (v - w) (by rw [Matrix.mulVec_sub, w573381, hw, sub_zero])
          (by simp only [Pi.sub_apply]; exact sub_eq_zero.2 hvw)
        exact sub_eq_zero.1 this
    _ = p := by rw [Finset.card_univ, ZMod.card]

theorem w583282 {p : ℕ} [Fact p.Prime] (M : Matrix (Fin 2) (Fin 2) (ZMod p))
    (S : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))) (Z : Finset (Fin 2 → ZMod p))
    (hcard : 2 * S.card * p + Z.card < p ^ 2)
    (h : ∀ v ∉ Z, ∃ R ∈ S, M.mulVec v = R.mulVec v ∨ M.mulVec v = -R.mulVec v) :
    ∃ R ∈ S, M = R ∨ M = -R := by
  by_contra w713276
  push Not at w713276
  classical
  let K : Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p) :=
    fun A => Finset.univ.filter fun v => A.mulVec v = 0
  have hsub : (Finset.univ : Finset (Fin 2 → ZMod p)) ⊆
      Z ∪ S.biUnion fun R => K (M - R) ∪ K (M + R) := by
    intro v _
    by_cases w573381 : v ∈ Z
    · exact Finset.mem_union_left _ w573381
    · obtain ⟨R, hR, h1 | h1⟩ := h v w573381
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨R, hR, Finset.mem_union_left _ ?_⟩)
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [Matrix.sub_mulVec, h1, sub_self]⟩
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨R, hR, Finset.mem_union_right _ ?_⟩)
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [Matrix.add_mulVec, h1, neg_add_cancel]⟩
  have hK : ∀ R ∈ S, (K (M - R) ∪ K (M + R)).card ≤ 2 * p := by
    intro R hR
    obtain ⟨h1, h2⟩ := w713276 R hR
    calc (K (M - R) ∪ K (M + R)).card ≤ (K (M - R)).card + (K (M + R)).card :=
          Finset.card_union_le _ _
      _ ≤ p + p := add_le_add (w982630 (sub_ne_zero.2 h1))
          (w982630 fun h0 => h2 (eq_neg_iff_add_eq_zero.2 h0))
      _ = 2 * p := by ring
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le Z (S.biUnion fun R => K (M - R) ∪ K (M + R))
  have h3 := Finset.card_biUnion_le_card_mul S (fun R => K (M - R) ∪ K (M + R)) (2 * p) hK
  rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at h1
  have h4 : S.card * (2 * p) = 2 * S.card * p := by ring
  omega

end w387988
