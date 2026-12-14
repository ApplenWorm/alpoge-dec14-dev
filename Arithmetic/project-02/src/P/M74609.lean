import P.M74670

noncomputable section
namespace w439130.v240138.w327514
open w563048.V Module

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsAlgClosed k] [CharZero k] [w523590 k F]

def v036057 (E : w385141 k F) (S : Finset (v921748 k F)) : w385141 k F := E - 2 • ∑ P ∈ S, v749107 P

omit [IsAlgClosed k] [CharZero k] [w523590 k F] in
theorem w890355 (E : w385141 k F) (S : Finset (v921748 k F)) (P : v921748 k F) :
    v036057 E S P = if P ∈ S then E P - 2 else E P := by
  simp only [v036057, Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.finsetSum_apply, Finsupp.single_apply,
    Finset.sum_ite_eq']
  split_ifs <;> simp

omit [IsAlgClosed k] [CharZero k] [w523590 k F] in
theorem w924496 (E : w385141 k F) (S : Finset (v921748 k F)) : v036057 E S ≤ E := fun P => by
  rw [w890355]; split_ifs <;> omega

omit [IsAlgClosed k] [CharZero k] [w523590 k F] in
theorem w807720 (E : w385141 k F) (S : Finset (v921748 k F)) : (v036057 E S).degree = E.degree - 2 * S.card := by
  simp [v036057, map_sub, map_nsmul, map_sum, Finsupp.degree_single]

theorem w555223 (w513829 : v240138.w090445) {E E' : w385141 k F} {P : v921748 k F} (hE : E' P = E P)
    (hd : 2 * (w236986 k F : ℤ) ≤ E'.degree) : ¬ w169090 E' ≤ w169090 (E - v749107 P) := fun h => by
  have e : w169090 (E' - v749107 P) = w169090 E' := le_antisymm (w916034 (sub_le_self _ (by simp))) fun x hx => by
    refine w459524.2 fun Q => ?_
    rcases eq_or_ne Q P with rfl | q
    · simpa [Finsupp.sub_apply, hE] using w459524.1 (h hx) Q
    · simpa [Finsupp.sub_apply, Finsupp.single_eq_of_ne q] using w459524.1 hx Q
  have r1 := (w513829 k F).1 E' (by omega)
  have r2 := (w513829 k F).1 (E' - v749107 P) (by rw [map_sub, Finsupp.degree_single]; omega)
  have e' : v750528 (E' - v749107 P) = v750528 E' := congrArg (fun V : Submodule k F => finrank k V) e
  rw [e', map_sub, Finsupp.degree_single] at r2
  omega

theorem w059859 {E : w385141 k F} {S T : Finset (v921748 k F)} {x : F} (hx : x ∈ w169090 E)
    (hS : ∀ P ∈ S, P.1 x = WithZero.exp (E P)) (hT : ∀ P ∈ T, P ∉ S → ¬ w169090 (v036057 E S) ≤ w169090 (E - v749107 P)) :
    ∃ y ∈ w169090 E, (∀ P ∈ S ∪ T, P.1 y = WithZero.exp (E P)) ∧
      ∀ P ∈ S, P.1 (y - x) ≤ WithZero.exp (E P - 2) := by
  classical
  set W := (k ∙ x) ⊔ w169090 (v036057 E S)
  have hW : W ≤ w169090 E := sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 hx) (w916034 (w924496 E S))
  have w130066 : ∀ P ∈ S, w169090 (v036057 E S) ≤ w169090 (E - v749107 P) := fun P hP => w916034 fun Q => by
    rw [w890355, Finsupp.sub_apply, Finsupp.single_apply]
    by_cases h : P = Q
    · subst h; simp only [hP, if_true]; omega
    · simp only [h, if_false, sub_zero]; split_ifs <;> omega
  obtain ⟨f, hf, hfe⟩ := w251077 hW (S ∪ T) fun P hP c => by
    by_cases h : P ∈ S
    · exact (v282529 hx).2 (hS P h) (c (Submodule.mem_sup_left (Submodule.mem_span_singleton_self x)))
    · exact hT P ((Finset.mem_union.1 hP).resolve_left h) h (le_sup_right.trans c)
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hf
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hy
  by_cases s0 : s = 0
  · subst s0
    refine ⟨_, hW hf, hfe, fun P hP => absurd (w130066 P hP hz) ?_⟩
    have := (v282529 (hW hf)).2 (hfe P (Finset.mem_union_left _ hP))
    simpa using this
  refine ⟨s⁻¹ • (s • x + z), Submodule.smul_mem _ _ (hW hf), fun P hP => ?_, fun P hP => ?_⟩
  · rw [Algebra.smul_def, map_mul, P.2.2 _ (inv_ne_zero s0), one_mul]
    exact hfe P hP
  · rw [smul_add, smul_smul, inv_mul_cancel₀ s0, one_smul, add_sub_cancel_left, Algebra.smul_def, map_mul,
      P.2.2 _ (inv_ne_zero s0), one_mul]
    have := w459524.1 hz P
    rwa [w890355, ite_eq_left_iff.mpr (fun h => absurd hP h)] at this

theorem v918387 (w513829 : v240138.w090445) {E : w385141 k F} {S : Finset (v921748 k F)} {τ : v921748 k F → F}
    (hτ : ∀ P ∈ S, P.1 (τ P) = WithZero.exp (E P)) (hE : 2 * (w236986 k F : ℤ) + 2 * S.card + 1 ≤ E.degree) :
    ∃ y₀ ∈ w169090 E, ∃ y₁ ∈ w169090 E, y₀ ≠ 0 ∧ (∀ P, P.1 y₀ = WithZero.exp (E P) ∨ P.1 y₁ = WithZero.exp (E P)) ∧
      ∀ P ∈ S, P.1 (y₀ - τ P) ≤ WithZero.exp (E P - 2) ∧
        P.1 (y₁ - τ P * (1 + P.u)) ≤ WithZero.exp (E P - 2) := by
  have hd : 2 * (w236986 k F : ℤ) ≤ (v036057 E S).degree := by rw [w807720]; omega
  have w123447 : ∀ P, P ∉ S → ¬ w169090 (v036057 E S) ≤ w169090 (E - v749107 P) := fun P hP =>
    w555223 w513829 (by rw [w890355, if_neg hP]) hd
  have lt : ∀ P : v921748 k F, WithZero.exp (E P - 2) < WithZero.exp (E P) := fun P => WithZero.exp_lt_exp.2 (by omega)
  have w324956 : ∀ a : v921748 k F → F, (∀ P ∈ S, P.1 (a P) ≤ WithZero.exp (E P)) →
      ∃ x ∈ w169090 E, ∀ P ∈ S, P.1 (x - a P) ≤ WithZero.exp (E P - 2) := by
    intro a ha
    have hα : (fun P => if P ∈ S then a P else 0) ∈ w691908 E := fun P => by
      by_cases h : P ∈ S
      · simpa [h] using ha P h
      · simp [h]
    obtain ⟨x, hx, h⟩ := (w513829 k F).2 E (v036057 E S) (w924496 E S) (by omega) _ hα
    refine ⟨x, hx, fun P hP => ?_⟩
    have h' : P.1 ((fun P => if P ∈ S then a P else 0) P - x) ≤ WithZero.exp (v036057 E S P) := h P
    rw [Valuation.map_sub_swap]
    simpa [hP, w890355] using h'
  have u1 : ∀ P : v921748 k F, P.1 (1 + P.u) = 1 := fun P =>
    Valuation.map_one_add_of_lt _ (by rw [P.w622521.1, ← WithZero.exp_zero]; exact WithZero.exp_lt_exp.2 (by omega))
  obtain ⟨x₀, hx₀, j₀⟩ := w324956 τ fun P hP => (hτ P hP).le
  obtain ⟨x₁, hx₁, j₁⟩ := w324956 (fun P => τ P * (1 + P.u)) fun P hP => by rw [map_mul, u1, mul_one, hτ P hP]
  have e₀ : ∀ P ∈ S, P.1 x₀ = WithZero.exp (E P) := fun P hP => by
    rw [← hτ P hP]; exact Valuation.map_eq_of_sub_lt _ ((j₀ P hP).trans_lt (by rw [hτ P hP]; exact lt P))
  have e₁ : ∀ P ∈ S, P.1 x₁ = WithZero.exp (E P) := fun P hP => by
    have : P.1 (τ P * (1 + P.u)) = WithZero.exp (E P) := by rw [map_mul, u1, mul_one, hτ P hP]
    rw [← this]; exact Valuation.map_eq_of_sub_lt _ ((j₁ P hP).trans_lt (by rw [this]; exact lt P))
  obtain ⟨P₀, hP₀⟩ := Infinite.exists_notMem_finset S
  obtain ⟨y₀, hy₀, f₀, g₀⟩ := w059859 (T := {P₀}) hx₀ e₀ fun P hP h => by
    rw [Finset.mem_singleton] at hP; subst hP; exact w123447 _ h
  have w253539 : y₀ ≠ 0 := w341990 (f₀ P₀ (by simp))
  have w118882 : {P : v921748 k F | P.1 y₀ ≠ WithZero.exp (E P)}.Finite := ((v926655 w253539).union E.support.finite_toSet).subset
    fun P h => by
      by_contra c
      simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not, Finset.mem_coe, Finsupp.mem_support_iff] at c
      exact h (by rw [c.1, c.2, WithZero.exp_zero])
  obtain ⟨y₁, hy₁, f₁, g₁⟩ := w059859 (T := w118882.toFinset) hx₁ e₁ fun P _ h => w123447 P h
  refine ⟨y₀, hy₀, y₁, hy₁, w253539, fun P => ?_, fun P hP => ⟨?_, ?_⟩⟩
  · by_cases h : P.1 y₀ = WithZero.exp (E P)
    · exact .inl h
    · exact .inr (f₁ P (Finset.mem_union_right _ (by simpa using h)))
  · rw [show y₀ - τ P = (y₀ - x₀) + (x₀ - τ P) by ring]
    exact Valuation.map_add_le _ (g₀ P hP) (j₀ P hP)
  · rw [show y₁ - τ P * (1 + P.u) = (y₁ - x₁) + (x₁ - τ P * (1 + P.u)) by ring]
    exact Valuation.map_add_le _ (g₁ P hP) (j₁ P hP)

end w439130.v240138.w327514
