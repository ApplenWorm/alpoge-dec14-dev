import Mathlib
set_option autoImplicit false

namespace w249175.P.w940399
open Height Module

theorem w731930 {F ι : Type} [Field F] [AdmissibleAbsValues F] (ζ x : ι → F) (h : ∀ i, IsOfFinOrder (ζ i)) : logHeight (fun i => ζ i * x i) = logHeight x := by
  have v1 : ∀ (v : AbsoluteValue F ℝ) i, v (ζ i * x i) = v (x i) := fun v i => by
    obtain ⟨n, n0, e⟩ := (h i).exists_pow_eq_one
    rw [map_mul, (pow_eq_one_iff_of_nonneg (v.nonneg _) n0.ne').1 (by rw [← map_pow, e, map_one]), one_mul]
  rcases eq_or_ne x 0 with rfl | n
  · exact congrArg logHeight (funext fun i => mul_zero _)
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, mulHeight_eq n,
    mulHeight_eq fun z => n (funext fun i => (mul_eq_zero.1 (congrFun z i)).resolve_left (h i).isUnit.ne_zero)]
  simp only [v1]

variable {Ω : Type} [Field Ω] [CharZero Ω] [Algebra.IsAlgebraic ℚ Ω]

theorem w397363 {α : Type} [Finite α] (z : α → Ω) : ∃ (F : Type) (_ : Field F) (_ : NumberField F) (i : F →+* Ω) (y : α → F), i ∘ y = z := by
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (Set.range z)) := IntermediateField.finiteDimensional_adjoin fun a _ => (Algebra.IsAlgebraic.isAlgebraic a).isIntegral
  exact ⟨IntermediateField.adjoin ℚ (Set.range z), inferInstance, .of_module_finite ℚ _, algebraMap _ _, fun a => ⟨z a, IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩⟩, rfl⟩

theorem w387315 {α β : Type} [Finite α] [Finite β] (z : α → Ω) (w : β → Ω) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (i : F →+* Ω) (x : α → F) (y : β → F), i ∘ x = z ∧ i ∘ y = w := by
  obtain ⟨F, _, _, i, y, e⟩ := w397363 (Sum.elim z w)
  exact ⟨F, inferInstance, inferInstance, i, y ∘ .inl, y ∘ .inr, congrArg (· ∘ Sum.inl) e, congrArg (· ∘ Sum.inr) e⟩

variable {h : ∀ {ι : Type} [Finite ι], (ι → Ω) → ℝ}
  (he : ∀ (ι F : Type) [Finite ι] [Field F] [NumberField F] (i : F →+* Ω) (y : ι → F), h (i ∘ y) = logHeight y / finrank ℚ F)
  {ι κ : Type} [Fintype ι] [Fintype κ] (x : ι → Ω) (y : κ → Ω)
include he

theorem v585129 : 0 ≤ h x := by
  obtain ⟨F, _, _, i, x, rfl⟩ := w397363 x
  rw [he]
  exact div_nonneg (logHeight_nonneg x) (Nat.cast_nonneg _)

theorem w942729 {c : Ω} (n : c ≠ 0) : h (c • x) = h x := by
  obtain ⟨F, _, _, i, x, d, rfl, e⟩ := w387315 x fun _ : Unit => c
  obtain rfl : i (d ()) = c := congrFun e ()
  rw [show i (d ()) • i ∘ x = i ∘ (d () • x) from funext fun a => (map_mul i _ _).symm, he, he, logHeight_smul_eq_logHeight x ((map_ne_zero i).1 n)]

theorem w391106 (s : Ω →+* Ω) : h (s ∘ x) = h x := by
  obtain ⟨F, _, _, i, x, rfl⟩ := w397363 x
  exact (he ι F (s.comp i) x).trans (he ι F i x).symm

theorem w482155 (a : x ≠ 0) (b : y ≠ 0) : h (fun p : ι × κ => x p.1 * y p.2) = h x + h y := by
  obtain ⟨F, _, _, i, x, y, rfl, rfl⟩ := w387315 x y
  rw [he, he, ← add_div, ← logHeight_fun_mul_eq (fun z => a (funext fun j => by simp [z])) fun z => b (funext fun j => by simp [z]), ← he _ F i]
  exact congrArg h (funext fun p => (map_mul i _ _).symm)

theorem w544947 (e : ℕ) : h (fun w : Fin e → ι => ∏ s, x (w s)) = e * h x := by
  obtain ⟨F, _, _, i, x, rfl⟩ := w397363 x
  rw [show (fun w : Fin e → ι => ∏ s, (i ∘ x) (w s)) = i ∘ fun w => ∏ s, x (w s) from funext fun w => (map_prod i _ _).symm, he, he, ← mul_div_assoc]
  congr 1
  rcases eq_or_ne x 0 with rfl | n
  · rw [logHeight_zero, mul_zero]
    rcases e with _ | e
    · exact logHeight_eq_zero_of_subsingleton _
    · exact (congrArg logHeight (funext fun w => by simp)).trans logHeight_zero
  · simpa using logHeight_fun_prod_eq (x := fun _ : Fin e => x) fun _ => n

theorem w582664 (k : ∀ j, y j = 0 ∨ ∃ i ζ, IsOfFinOrder ζ ∧ y j = ζ * x i) : h y ≤ h x := by
  have : ∀ j, ∃ (ζ : Ω) (o : ι ⊕ Unit), IsOfFinOrder ζ ∧ y j = ζ * Sum.elim x 0 o := fun j =>
    (k j).elim (fun z => ⟨1, .inr (), .one, z.trans (mul_zero _).symm⟩) fun ⟨i, ζ, a, b⟩ => ⟨ζ, .inl i, a, b⟩
  choose ζ o f e using this
  obtain ⟨F, _, _, i, x, ζ, rfl, rfl⟩ := w387315 x ζ
  rw [show y = i ∘ fun j => ζ j * Sum.elim x 0 (o j) from funext fun j => by rw [e]; rcases w : o j with a | a <;> simp [w], he, he,
    w731930 _ _ fun j => (Function.Injective.isOfFinOrder_iff (f := i.toMonoidHom) i.injective).1 (f j)]
  exact div_le_div_of_nonneg_right ((logHeight_comp_le o _).trans_eq (logHeight_sumElim_zero_eq x)) (Nat.cast_nonneg _)

theorem w426023 : h (fun o : Option (ι ⊕ κ) => o.elim 1 (Sum.elim x y)) ≤ h (fun o : Option ι => o.elim 1 x) + h fun o : Option κ => o.elim 1 y := by
  rw [← w482155 he _ _ (fun z => one_ne_zero (congrFun z none)) fun z => one_ne_zero (congrFun z none)]
  refine w582664 he _ _ fun o => .inr ?_
  rcases o with _ | a | a
  exacts [⟨(none, none), 1, .one, by simp⟩, ⟨(some a, none), 1, .one, by simp⟩, ⟨(none, some a), 1, .one, by simp⟩]

theorem v642264 (a : κ × ι → Ω) : h (fun j => ∑ i, a (j, i) * x i) ≤ h a + h x + Real.log (Fintype.card ι) := by
  obtain ⟨F, _, _, i, x, a, rfl, rfl⟩ := w387315 x a
  have p : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have := logHeight_linearMap_apply_le a x
  rw [NumberField.totalWeight_eq_finrank, Nat.card_eq_fintype_card] at this
  rw [show (fun j => ∑ l, (i ∘ a) (j, l) * (i ∘ x) l) = i ∘ fun j => ∑ l, a (j, l) * x l from funext fun j => by simp, he, he, he, ← add_div, div_add' _ _ _ p.ne']
  exact div_le_div_of_nonneg_right (by linarith) p.le

end w249175.P.w940399
