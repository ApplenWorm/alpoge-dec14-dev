module

public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.RingTheory.LocalRing.Basic

@[expose] public section

namespace w920300.v493898.w275942

variable {R Δ : Type} [CommRing R] [Fintype Δ] [DecidableEq Δ]

private theorem w320397 (P : Matrix Δ Δ R → Prop)
    (w592256 : ∀ (g : Matrix Δ Δ R) (α γ : Δ) (c : R), α ≠ γ → P g → P (Matrix.transvection α γ c * g))
    {g : Matrix Δ Δ R} {α γ : Δ} (c : R) (h : α ≠ γ)
    (hg : P (Matrix.transvection α γ c * g)) : P g := by
  have := w592256 _ α γ (-c) h hg
  rwa [← Matrix.mul_assoc, Matrix.transvection_mul_transvection_same _ _ h, neg_add_cancel,
    Matrix.transvection_zero, Matrix.one_mul] at this

private theorem w631409 {g : Matrix Δ Δ R} (hg : IsUnit g) {α γ : Δ} (c : R)
    (h : α ≠ γ) : IsUnit (Matrix.transvection α γ c * g) := by
  refine IsUnit.mul ⟨⟨Matrix.transvection α γ c, Matrix.transvection α γ (-c), ?_, ?_⟩, rfl⟩ hg
  · rw [Matrix.transvection_mul_transvection_same _ _ h, add_neg_cancel, Matrix.transvection_zero]
  · rw [Matrix.transvection_mul_transvection_same _ _ h, neg_add_cancel, Matrix.transvection_zero]

private theorem w177701 [IsLocalRing R] {g h : Matrix Δ Δ R} (w922449 : h * g = 1) {s : Finset Δ} {a : Δ}
    (ha : a ∈ s) (hinv : ∀ j ∉ s, IsUnit (g j j) ∧ ∀ i, i ≠ j → g i j = 0) :
    ∃ i ∈ s, IsUnit (g i a) := by
  by_contra w713276
  simp only [not_exists, not_and] at w713276
  have w579418 : ∀ k ∉ s, h a k = 0 := by
    intro k hk
    have hk' : (h * g) a k = 0 := by
      rw [w922449, Matrix.one_apply_ne (by rintro rfl; exact hk ha)]
    rw [Matrix.mul_apply, Finset.sum_eq_single k
      (fun b _ hb => by rw [(hinv k hk).2 b hb, mul_zero]) (by simp)] at hk'
    exact ((hinv k hk).1.mul_left_eq_zero).mp hk'
  have h1 : (h * g) a a ∈ nonunits R := by
    rw [Matrix.mul_apply]
    refine Finset.sum_induction _ (· ∈ nonunits R) (fun _ _ hx hy => IsLocalRing.nonunits_add hx hy)
      (zero_mem_nonunits.mpr zero_ne_one) fun k _ => ?_
    by_cases hk : k ∈ s
    · exact mul_mem_nonunits_right (mem_nonunits_iff.mpr (w713276 k hk))
    · rw [w579418 k hk, zero_mul]
      exact zero_mem_nonunits.mpr zero_ne_one
  rw [w922449, Matrix.one_apply_eq] at h1
  exact mem_nonunits_iff.mp h1 isUnit_one

private theorem w695589 (P : Matrix Δ Δ R → Prop)
    (w592256 : ∀ (g : Matrix Δ Δ R) (α γ : Δ) (c : R), α ≠ γ → P g → P (Matrix.transvection α γ c * g))
    {s : Finset Δ} {a : Δ}
    (ih : ∀ g : Matrix Δ Δ R, IsUnit g → (∀ j ∉ s, IsUnit (g j j) ∧ ∀ i, i ≠ j → g i j = 0) → P g)
    (t : Finset Δ) : ∀ g : Matrix Δ Δ R, IsUnit g →
      (∀ j ∉ insert a s, IsUnit (g j j) ∧ ∀ i, i ≠ j → g i j = 0) →
      IsUnit (g a a) → (∀ x ∉ t, x ≠ a → g x a = 0) → P g := by
  induction t using Finset.induction_on with
  | empty =>
    intro g hg hinv w755944 w005232
    refine ih g hg fun j hj => ?_
    by_cases w110581 : j = a
    · subst w110581
      exact ⟨w755944, fun i hi => w005232 i (Finset.notMem_empty i) hi⟩
    · exact hinv j (by simp [w110581, hj])
  | insert x t hx w340218 =>
    intro g hg hinv w755944 w005232
    by_cases hxa : x = a
    · refine w340218 g hg hinv w755944 fun y hy hya => w005232 y ?_ hya
      simp only [Finset.mem_insert, not_or]
      exact ⟨fun hyx => hya (hyx.trans hxa), hy⟩
    · apply w320397 P w592256 (-(g x a * ↑(w755944.unit⁻¹))) hxa
      have w908846 : ∀ y, y ≠ x → ∀ b,
          (Matrix.transvection x a (-(g x a * ↑(w755944.unit⁻¹))) * g) y b = g y b :=
        fun y hy b => Matrix.transvection_mul_apply_of_ne _ _ _ _ hy _ _
      have w522744 : ∀ j ∉ insert a s, ∀ y,
          (Matrix.transvection x a (-(g x a * ↑(w755944.unit⁻¹))) * g) y j = g y j := by
        intro j hj y
        by_cases hyx : y = x
        · subst hyx
          have haj : a ≠ j := by rintro rfl; exact hj (Finset.mem_insert_self _ _)
          rw [Matrix.transvection_mul_apply_same, (hinv j hj).2 a haj, mul_zero, add_zero]
        · exact w908846 y hyx j
      refine w340218 _ (w631409 hg _ hxa) (fun j hj => ?_) ?_ ?_
      · refine ⟨by rw [w522744 j hj]; exact (hinv j hj).1, fun i hi => ?_⟩
        rw [w522744 j hj]
        exact (hinv j hj).2 i hi
      · rw [w908846 a (Ne.symm hxa)]
        exact w755944
      · intro y hy hya
        by_cases hyx : y = x
        · subst hyx
          rw [Matrix.transvection_mul_apply_same, neg_mul, mul_assoc, IsUnit.val_inv_mul,
            mul_one, add_neg_cancel]
        · rw [w908846 y hyx]
          refine w005232 y ?_ hya
          simp only [Finset.mem_insert, not_or]
          exact ⟨hyx, hy⟩

private theorem w520498 [IsLocalRing R] (P : Matrix Δ Δ R → Prop)
    (hdiag : ∀ d : Δ → Rˣ, P (Matrix.diagonal fun i => (d i : R)))
    (w592256 : ∀ (g : Matrix Δ Δ R) (α γ : Δ) (c : R), α ≠ γ → P g → P (Matrix.transvection α γ c * g))
    (s : Finset Δ) : ∀ g : Matrix Δ Δ R, IsUnit g →
      (∀ j ∉ s, IsUnit (g j j) ∧ ∀ i, i ≠ j → g i j = 0) → P g := by
  induction s using Finset.induction_on with
  | empty =>
    intro g _ hinv
    have hg : g = Matrix.diagonal fun j => ((hinv j (Finset.notMem_empty j)).1.unit : R) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp
      · rw [Matrix.diagonal_apply_ne _ hij, (hinv j (Finset.notMem_empty j)).2 i hij]
    rw [hg]
    exact hdiag _
  | insert a s w994966 ih =>
    intro g hg hinv
    obtain ⟨u, hu⟩ := hg
    obtain ⟨i, his, hi⟩ := w177701 (h := ((u⁻¹ : (Matrix Δ Δ R)ˣ) : Matrix Δ Δ R))
      (by rw [← hu]; exact u.inv_mul) (Finset.mem_insert_self a s) hinv
    have hg : IsUnit g := ⟨u, hu⟩
    have key : ∀ g : Matrix Δ Δ R, IsUnit g →
        (∀ j ∉ insert a s, IsUnit (g j j) ∧ ∀ i, i ≠ j → g i j = 0) → IsUnit (g a a) → P g :=
      fun g hg hinv hp => w695589 P w592256 ih Finset.univ g hg hinv hp
        (fun x hx => absurd (Finset.mem_univ x) hx)
    by_cases hp : IsUnit (g a a)
    · exact key g hg hinv hp
    · have hia : a ≠ i := by rintro rfl; exact hp hi
      apply w320397           P w592256 1 hia
      have w908846 : ∀ y, y ≠ a → ∀ b, (Matrix.transvection a i (1 : R) * g) y b = g y b :=
        fun y hy b => Matrix.transvection_mul_apply_of_ne _ _ _ _ hy _ _
      have w522744 : ∀ j ∉ insert a s, ∀ y, (Matrix.transvection a i (1 : R) * g) y j = g y j := by
        intro j hj y
        by_cases hya : y = a
        · subst hya
          have hij : i ≠ j := by rintro rfl; exact hj his
          rw [Matrix.transvection_mul_apply_same, (hinv j hj).2 i hij, mul_zero, add_zero]
        · exact w908846 y hya j
      refine key _ (w631409 hg _ hia) (fun j hj => ?_) ?_
      · refine ⟨by rw [w522744 j hj]; exact (hinv j hj).1, fun y hy => ?_⟩
        rw [w522744 j hj]
        exact (hinv j hj).2 y hy
      · rw [Matrix.transvection_mul_apply_same, one_mul]
        by_contra H
        have hm := IsLocalRing.nonunits_add (a := g a a + g i a) (b := -g a a)
          (mem_nonunits_iff.mpr H) (mem_nonunits_iff.mpr (by rwa [IsUnit.neg_iff]))
        have hsum : g a a + g i a + -g a a = g i a := by ring
        rw [hsum] at hm
        exact mem_nonunits_iff.mp hm hi

theorem w978092 {R Δ : Type} [CommRing R] [IsLocalRing R] [Fintype Δ] [DecidableEq Δ]
    (P : Matrix Δ Δ R → Prop) (hdiag : ∀ d : Δ → Rˣ, P (Matrix.diagonal fun i => (d i : R)))
    (w592256 : ∀ (g : Matrix Δ Δ R) (α γ : Δ) (c : R), α ≠ γ → P g → P (Matrix.transvection α γ c * g))
    (g : (Matrix Δ Δ R)ˣ) : P g :=
  w520498 P hdiag w592256 Finset.univ g g.isUnit fun j hj => absurd (Finset.mem_univ j) hj

end w920300.v493898.w275942
