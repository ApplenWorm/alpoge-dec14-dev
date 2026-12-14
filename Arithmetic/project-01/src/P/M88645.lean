import P.M72626

noncomputable section
namespace w439130.w078010
namespace w067652

variable {F : Type} [Field F] {s r : ℕ}

theorem w147393 (x : Fin s ⊕ Fin r → F)
    (V : Matrix (Fin s) (Fin s ⊕ Fin r) F) (hx : ∀ l, x l ≠ 0)
    (hV : ∀ i j, V i (.inl j) = if i = j then 1 else 0) :
    Function.Injective (w587613 x V).mulVec := by
  intro a b h
  funext j
  have h' := congrFun h (.inl j)
  simp only [Matrix.mulVec, dotProduct, w587613, hV, ite_div, one_div, zero_div, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h'
  exact mul_left_cancel₀ (inv_ne_zero (hx _)) h'

theorem w006640 (x : Fin s ⊕ Fin r → F) (V : Matrix (Fin s) (Fin s ⊕ Fin r) F)
    (C : Matrix (Fin s) (Fin s) F) (a : Fin s) (l : Fin s ⊕ Fin r) :
    Matrix.vecMul (fun b => C b a) V l / x l = (w587613 x V * C) l a := by
  simp only [Matrix.vecMul, dotProduct, Matrix.mul_apply, w587613, Finset.sum_div]
  exact Finset.sum_congr rfl fun b _ => by ring

end w067652

open w067652 in
theorem w709685 : w067652 := by
  intro w159613 F _ _ k s r x V Φ S J _ hx hV w908336 hns
  obtain ⟨C, L, hC, hmono, w700477, hsum, w708111⟩ := w159613 F (Fin s ⊕ Fin r) s (w587613 x V) Φ S
    (w147393 x V hx hV) fun w => ⟨(w908336 w).1, (w908336 w).2.1, (w908336 w).2.2.1⟩
  refine ⟨w587613 x V * C, L, ⟨⟨C, hC, rfl⟩, hmono, w700477, hsum, w708111⟩, fun a => ?_⟩
  by_contra hle
  replace hle := not_lt.mp hle
  refine hns ⟨fun b => C b a, fun h0 => hC (Matrix.det_eq_zero_of_column_eq_zero a
    fun b => congrFun h0 b), fun w => (w908336 w).2.2.2 _ fun l => ?_, fun w l => ?_⟩
  · have w990265 : (fun l => Matrix.vecMul (fun b => C b a) V l / x l) =
        fun l => (w587613 x V * C) l a := funext (w006640 x V C a)
    rw [w990265]
    exact (w700477 l a).1 w
  · rw [w006640]
    exact ((w700477 l a).2 w).trans (Real.exp_le_exp.mpr hle)

end w439130.w078010
