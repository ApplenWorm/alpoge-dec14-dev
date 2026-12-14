module

public import P.M09017

@[expose] public section

namespace w387988

open Finset

variable {L : Type} [Field L] {v : AbsoluteValue L ℝ}

private lemma w439374 (w573381 : IsNonarchimedean v) (a b : L) : v (a - b) ≤ v a ⊔ v b := by
  have h := w573381 a (-b)
  rwa [← sub_eq_add_neg, AbsoluteValue.map_neg] at h

private lemma w764892 (w573381 : IsNonarchimedean v) {X : Type} (s : Finset X) (f : X → L)
    (hf : ∀ x, v (f x) ≤ 1) : v (∑ x ∈ s, f x) ≤ 1 := by
  classical
  refine Finset.induction_on s (by simp) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha]
  exact (w573381 _ _).trans (sup_le (hf a) ih)

private lemma w305733 {M : ℕ} {ζ : L} (hζ : IsPrimitiveRoot ζ M)
    (hM : 0 < M) (k : ℕ) : v (ζ ^ k) = 1 := by
  have h1 : v ζ ^ M = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
  have h2 : v ζ = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg ζ) hM.ne').1 h1
  rw [map_pow, h2, one_pow]

private lemma w011027 (w573381 : IsNonarchimedean v) {M : ℕ} {ζ : L}
    (hζ : IsPrimitiveRoot ζ M) (hM : v M = 1) {k : ℕ} (w532320 : 0 < k) (w433931 : k < M) :
    v (1 - ζ ^ k) = 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, M = n + 1 := ⟨M - 1, by omega⟩
  have hle : ∀ j, v (1 - ζ ^ j) ≤ 1 := fun j => by
    refine (w439374 w573381 _ _).trans (sup_le ?_ ?_)
    · rw [map_one]
    · rw [w305733 hζ (Nat.succ_pos n)]
  have w728137 : ∏ j ∈ range n, v (1 - ζ ^ (j + 1)) = 1 := by
    rw [← map_prod, hζ.prod_one_sub_pow_eq_order]
    exact_mod_cast hM
  have hmem : k - 1 ∈ range n := mem_range.2 (by omega)
  rw [← mul_prod_erase (range n) (fun j => v (1 - ζ ^ (j + 1))) hmem] at w728137
  rw [Nat.sub_add_cancel w532320] at w728137
  have w220781 : ∏ j ∈ (range n).erase (k - 1), v (1 - ζ ^ (j + 1)) ≤ 1 :=
    prod_le_one₀ (fun _ _ => v.nonneg _) (fun j _ => hle _)
  refine le_antisymm (hle k) ?_
  calc (1 : ℝ) = _ := w728137.symm
    _ ≤ v (1 - ζ ^ k) := mul_le_of_le_one_right (v.nonneg _) w220781

private lemma w986244 (w573381 : IsNonarchimedean v) {M : ℕ} {ζ : L}
    (hζ : IsPrimitiveRoot ζ M) (hM : v M = 1) {a b : ℕ} (ha : a < M) (hb : b < M)
    (hab : a ≠ b) : v (ζ ^ a - ζ ^ b) = 1 := by
  have w646646 : 0 < M := by omega
  rcases lt_or_gt_of_ne hab with h | h
  · have e : ζ ^ a - ζ ^ b = ζ ^ a * (1 - ζ ^ (b - a)) := by
      rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' h.le]
    rw [e, map_mul, w305733 hζ w646646,
      w011027 w573381 hζ hM (by omega) (by omega), one_mul]
  · have e : ζ ^ a - ζ ^ b = -(ζ ^ b * (1 - ζ ^ (a - b))) := by
      rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' h.le, neg_sub]
    rw [e, AbsoluteValue.map_neg, map_mul, w305733 hζ w646646,
      w011027 w573381 hζ hM (by omega) (by omega), one_mul]

private lemma w724466 (w573381 : IsNonarchimedean v) {X : Type} [Fintype X]
    [DecidableEq X]
    (w : X → L) {M : ℕ} {ζ : L} (hζ : IsPrimitiveRoot ζ M) (hM : v M = 1)
    (hw : ∃ x, v (w x) = 1) :
    #(univ.filter fun g : X → Fin M => v (∑ x, ζ ^ (g x : ℕ) * w x) < 1) ≤
      M ^ (Fintype.card X - 1) := by
  obtain ⟨x₀, hx₀⟩ := hw
  have hcard : Fintype.card ({y // y ≠ x₀} → Fin M) = M ^ (Fintype.card X - 1) := by
    simp [Fintype.card_subtype_compl]
  rw [← hcard, ← card_univ]
  refine card_le_card_of_injOn (fun g y => g y) (fun _ _ => mem_univ _) ?_
  intro g hg g' hg' hgg'
  have hlt := (mem_filter.1 (mem_coe.1 hg)).2
  have hlt' := (mem_filter.1 (mem_coe.1 hg')).2
  have hoff : ∀ y, y ≠ x₀ → g y = g' y := fun y hy => congrFun hgg' ⟨y, hy⟩
  by_contra w713276
  have h0 : g x₀ ≠ g' x₀ := by
    intro h
    apply w713276
    funext y
    by_cases hy : y = x₀
    · rw [hy]; exact h
    · exact hoff y hy
  have hdiff : (∑ x, ζ ^ (g x : ℕ) * w x) - ∑ x, ζ ^ (g' x : ℕ) * w x =
      (ζ ^ (g x₀ : ℕ) - ζ ^ (g' x₀ : ℕ)) * w x₀ := by
    rw [← sum_sub_distrib, sum_eq_single x₀]
    · ring
    · intro y _ hy
      rw [hoff y hy, sub_self]
    · intro h
      exact absurd (mem_univ x₀) h
  have h := (w439374 w573381 _ _).trans_lt (sup_lt_iff.2 ⟨hlt, hlt'⟩)
  rw [hdiff, map_mul, hx₀, mul_one,
    w986244 w573381 hζ hM (g x₀).isLt (g' x₀).isLt (fun h => h0 (Fin.ext h))] at h
  exact lt_irrefl _ h

theorem w398190 : w972354 := by
  classical
  intro L _ v ι X _ _ u M ζ w573381 hζ hM hcard hle hunit
  by_cases hι : IsEmpty ι
  · exact ⟨0, fun i => isEmptyElim i⟩
  rw [not_isEmpty_iff] at hι
  obtain ⟨i₀⟩ := hι
  obtain ⟨x₀, -⟩ := hunit i₀
  have hX : 0 < Fintype.card X := Fintype.card_pos_iff.2 ⟨x₀⟩
  have w976501 : Fintype.card ι < M := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hX) hcard
  have w646646 : 0 < M := by omega
  by_contra hno
  push Not at hno
  have hcover : (univ : Finset (X → Fin M)) ⊆ univ.biUnion fun i =>
      univ.filter fun g : X → Fin M => v (∑ x, ζ ^ (g x : ℕ) * u i x) < 1 := by
    intro g _
    obtain ⟨i, hi⟩ := hno fun x => g x
    refine mem_biUnion.2 ⟨i, mem_univ _, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
    refine lt_of_le_of_ne (w764892 w573381 _ _ fun x => ?_) hi
    rw [map_mul, w305733 hζ w646646, one_mul]
    exact hle i x
  have h1 := (card_le_card hcover).trans card_biUnion_le
  have h2 : ∑ i, #(univ.filter fun g : X → Fin M => v (∑ x, ζ ^ (g x : ℕ) * u i x) < 1) ≤
      Fintype.card ι * M ^ (Fintype.card X - 1) := by
    calc _ ≤ ∑ _i : ι, M ^ (Fintype.card X - 1) :=
          sum_le_sum fun i _ => w724466 w573381 (u i) hζ hM (hunit i)
      _ = _ := by rw [sum_const, card_univ, smul_eq_mul]
  rw [card_univ, Fintype.card_fun, Fintype.card_fin] at h1
  have h3 : M ^ Fintype.card X = M * M ^ (Fintype.card X - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hX]
  have h4 : 0 < M ^ (Fintype.card X - 1) := pow_pos w646646 _
  have h5 := h1.trans h2
  rw [h3] at h5
  exact absurd h5 (not_le.2 (mul_lt_mul_of_pos_right w976501 h4))

end w387988
