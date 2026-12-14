import P.M70914
import P.M13587

namespace w439130.w902588.v878938

open Module TensorProduct
open scoped NNReal Classical

namespace w229904

variable {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F] (hC : w325526) (P : w877358 k F)
include hC

theorem v767216 : P.val (0 : F) = 0 :=
  P.v994837 hC.w633397 hC.w252861 hC.w041664 hC.w701526 (c := 0) (Or.inl (by simp))

theorem w235626 (z : F) (j : ℤ) : P.v010477 z j 0 = 0 := by
  have hr : ∀ m, P.v706487 z 0 m = 0 := by
    intro m
    induction m with
    | zero => simp [w877358.v706487]
    | succ m ih => simp [w877358.v706487, ih, v767216 hC P]
  unfold w877358.v010477
  split_ifs
  · rfl
  · rw [hr, v767216 hC P]

theorem w041900 {z g : F} {m : ℤ} (hz : P.v121985 z = 1) (h : ∀ i < m, P.v010477 z i g = 0) : P.v494659 m g := by
  by_cases hg : g = 0
  · exact Or.inl hg
  refine Or.inr ?_
  by_contra hlt
  push Not at hlt
  exact (hC.w604795 k F P z g hz hg).2 (h _ hlt)

theorem w710134 {z g : F} {m i : ℤ} (hz : P.v121985 z = 1) (hg : P.v494659 m g) (hi : i < m) : P.v010477 z i g = 0 := by
  by_cases h0 : g = 0
  · rw [h0]; exact w235626 hC P z i
  · exact (hC.w604795 k F P z g hz h0).1 i (lt_of_lt_of_le hi ((P.w428718 h0).1 hg))

end w229904

open w229904 in
theorem w813725 : w301624 := by
  intro hC k F _ _ _ _ X P z hz
  have w881154 : ∀ (d : Derivation ℤ k k) a, w076961 d a →
      (∀ e ≤ (1 : ℤ), P.v494659 e (a z) → ∀ n f, P.v494659 n f → P.v494659 (n + e - 1) (a f)) ∧
      (P.v494659 0 (a z) → ∀ f, P.v494659 0 f → P.v494659 0 (a f)) ∧
      (a z ≠ 0 → P.v121985 (a z) = 0 → ∀ f, P.v121985 f ≠ 0 → a f ≠ 0 ∧ P.v121985 (a f) = P.v121985 f - 1) := by
    intro d a hl
    have w193190 := hC.w078483 k F P z a d hz hl
    have hi : ∀ e ≤ (1 : ℤ), P.v494659 e (a z) → ∀ n f, P.v494659 n f → P.v494659 (n + e - 1) (a f) := by
      intro e he hae n f hf
      apply w041900 hC P hz
      intro i hi
      rw [w193190.2 f i, w710134 hC P hz hf (show i < n by omega), map_zero, zero_add]
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_Icc] at hj
      by_cases w852336 : a z = 0
      · rw [w852336, w235626 hC P, zero_mul, zero_mul]
      · have hj' : e ≤ j := ((P.w428718 w852336).1 hae).trans hj.1
        rw [w710134 hC P hz hf (show i - j + 1 < n by omega), mul_zero]
    refine ⟨hi, ?_, ?_⟩
    · intro h0 f hf
      have := w193190.1.2 ((hC.w130204 k F P _).2 h0)
      exact (hC.w130204 k F P _).1 (this f ((hC.w130204 k F P f).2 hf))
    · intro w852336 w472461 f hf
      have w029106 : f ≠ 0 := fun h => hf (by rw [h, P.v511322])
      have : CharZero k := w030724.w734117 (k := k) (F := F)
      have hc : P.v010477 z (P.v121985 f - 1) (a f) ≠ 0 := by
        rw [w193190.2 f (P.v121985 f - 1), w710134 hC P hz ((P.w428718 w029106).2 le_rfl) (by omega), map_zero, zero_add,
          w472461, show P.v121985 f - 1 + 1 - P.v121985 f = 0 by ring, Finset.Icc_self, Finset.sum_singleton,
          show P.v121985 f - 1 - 0 + 1 = P.v121985 f by ring]
        refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
        · have := (hC.w604795 k F P z (a z) hz w852336).2
          rwa [w472461] at this
        · exact_mod_cast hf
        · exact (hC.w604795 k F P z f hz w029106).2
      have w713276 : a f ≠ 0 := fun h => hc (by rw [h, w235626 hC P])
      refine ⟨w713276, le_antisymm ?_ ?_⟩
      · by_contra hlt
        push Not at hlt
        exact hc (w710134 hC P hz ((P.w428718 w713276).2 le_rfl) hlt)
      · have h1 := hi 0 (by norm_num) (Or.inr (by rw [w472461])) (P.v121985 f) f ((P.w428718 w029106).2 le_rfl)
        have := (P.w428718 w713276).1 h1
        omega
  refine ⟨w881154, fun f hf => ?_⟩
  set δ : Derivation k F F := (X.D z)⁻¹ • X.D with w930953
  have hDz := X.w489988 hC.w041664 hC.w348956 hC.w302471 P hz
  have w035517 : δ z = 1 := by
    rw [w930953, Derivation.smul_apply, smul_eq_mul, inv_mul_cancel₀ hDz]
  obtain ⟨h1, h2, h3⟩ := w881154 0 _ (w004236 δ)
  have hR : ∀ g, (δ.restrictScalars ℤ) g = δ g := fun _ => rfl
  simp only [hR] at h1 h2 h3
  have w333658 : P.v494659 0 (δ z) := by rw [w035517]; exact Or.inr (by rw [P.v976526 hC.w633397])
  have hreg : ∀ (j : ℕ) g, P.v494659 0 g → P.v494659 0 (δ^[j] g) := by
    intro j
    induction j with
    | zero => intro g hg; simpa using hg
    | succ j ih =>
      intro g hg
      rw [Function.iterate_succ_apply']
      exact h2 w333658 _ (ih g hg)
  have w127870 : ∀ (m : ℤ) g, P.v494659 m g → P.v494659 (m - 1) (δ g) := fun m g hg => by
    simpa using h1 0 (by norm_num) w333658 m g hg
  have w886878 : ∀ g, P.v121985 g ≠ 0 → δ g ≠ 0 ∧ P.v121985 (δ g) = P.v121985 g - 1 :=
    h3 (by rw [w035517]; exact one_ne_zero) (by rw [w035517, P.v976526 hC.w633397])
  refine ⟨fun j => hreg j f hf, fun n => ⟨fun hn j hj => ?_, ?_⟩⟩
  · have w571671 : ∀ j : ℕ, P.v494659 ((n : ℤ) - j) (δ^[j] f) := by
      intro j
      induction j with
      | zero => simpa using hn
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        have := w127870 _ _ ih
        push_cast
        rwa [sub_sub] at this
    apply P.v994837 hC.w633397 hC.w252861 hC.w041664 hC.w701526
    rw [map_zero, sub_zero]
    exact P.w826404 (by omega) (w571671 j)
  · induction n generalizing f with
    | zero => intro _; simpa using hf
    | succ n ih =>
      intro h
      have hn : P.v494659 n f := ih f hf (fun j hj => h j (by omega))
      by_cases w029106 : f = 0
      · exact Or.inl w029106
      rw [P.w428718 w029106] at hn ⊢
      by_contra hlt
      push Not at hlt
      have heq : P.v121985 f = n := by push_cast at hlt; omega
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · have w573381 : P.val f = 0 := by simpa using h 0 (by omega)
        have := P.w086193 hC.w701526      hf
        rw [w573381, map_zero, sub_zero, P.w428718 w029106] at this
        omega
      · obtain ⟨w713276, w472461⟩ := w886878 f (by omega)
        have w227763 := ih (δ f) (h2 w333658 f hf) (fun j hj => by
          rw [← Function.iterate_succ_apply]; exact h (j + 1) (by omega))
        have := (P.w428718 w713276).1 w227763
        omega

end w439130.w902588.v878938
