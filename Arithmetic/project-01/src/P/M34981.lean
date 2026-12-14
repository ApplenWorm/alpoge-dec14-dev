import P.M04844

set_option autoImplicit false
noncomputable section
namespace w230523
open Matrix Complex
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev v510590 {R : Type} (x : ι × ι → R) (j : ι) : ι → R := fun i => x (i, j)

theorem w238517 {R : Type} [CommRing R] (A : Matrix ι ι R) (x : ι × ι → R) (j : ι) : v510590 (w236842 A *ᵥ x) j = A *ᵥ v510590 x j := by
  ext i
  simp [w236842, mulVec, dotProduct, blockDiagonal_apply, Fintype.sum_prod_type]

theorem w753776 (E : Matrix ι ι ℤ) (x y : ι × ι → ℝ) : v407895 (w236842 E) x y = ∑ j, v407895 E (v510590 x j) (v510590 y j) := by
  have : (w236842 E).map (Int.cast : ℤ → ℝ) = w236842 (E.map Int.cast) := blockDiagonal_map _ _ Int.cast_zero
  simp only [v407895, this, ← w238517, dotProduct, Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem w255940 (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (x : ι × ι → ℝ) :
    w142498 (w236842 E) (w236842 J) x = ∑ j, w142498 E J (v510590 x j) := by simp only [w142498, w753776, w238517]

theorem w442157 (E : Matrix ι ι ℤ) (x y : ι × ι → ℝ) :
    w221971 (v407895 (w236842 E) x y / 2) = ∏ j, w221971 (v407895 E (v510590 x j) (v510590 y j) / 2) := by
  simp only [w221971, w753776, Finset.sum_div, ofReal_sum, Finset.mul_sum, exp_sum]

theorem w307144 (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) (y p : ι × ι → ℝ) :
    w062698 (w236842 E) y (w857491 θ) p = ∏ j, w062698 E (v510590 y j) θ (v510590 p j) := by
  simp only [w062698, w442157, Finset.prod_mul_distrib]
  rfl

theorem w121036 {R : Type} [CommRing R] {A : Matrix ι ι R} (h : A * A = -1) : w236842 A * w236842 A = -1 := by
  rw [w236842, ← blockDiagonal_mul, ← blockDiagonal_one, ← blockDiagonal_neg]
  exact congrArg _ (funext fun _ => h)

theorem w442639 {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} (h : w704041 E J) : w704041 (w236842 E) (w236842 J) where
  w313531 := by
    rw [w236842, blockDiagonal_transpose, ← blockDiagonal_neg]
    exact congrArg _ (funext fun _ => h.w313531)
  w317477 := by
    rw [w236842, det_blockDiagonal, Finset.prod_const]
    exact h.w317477.pow _
  sq := w121036 h.sq
  sym x y := by simp only [w753776, w238517, h.sym (v510590 x _)]
  pos x hx := by
    obtain ⟨⟨i, j⟩, hp⟩ := Function.ne_iff.1 hx
    rw [w255940]
    refine Finset.sum_pos' (fun l _ => ?_) ⟨j, Finset.mem_univ _, h.pos _ fun h => hp (congrFun h i)⟩
    obtain e | e := eq_or_ne (v510590 x l) 0
    exacts [by simp [e, w142498, v407895], (h.pos _ e).le]

omit [DecidableEq ι] in
theorem w685651 {f : ι → ℂ} {η : ℝ} (h : ∀ j, ‖f j‖ ≤ Real.exp η) :
    ‖∏ j, f j‖ ≤ Real.exp (Fintype.card ι * η) := by
  rw [norm_prod, Real.exp_nat_mul, ← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => h j

theorem w897001 {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {θ : (ι → ℝ) → ℂ} (T : w385834 E J θ) : w385834 (w236842 E) (w236842 J) (w857491 θ) := by
  refine ⟨w442639 T.w455305, ⟨continuous_finset_prod _ fun j _ => T.w499379.cont.comp (by fun_prop), fun q w => ?_⟩,
    fun a => ?_, fun x => Finset.prod_congr rfl fun j _ => T.even (v510590 x j), fun h => T.ne (funext fun x => ?_)⟩
  · convert Differentiable.fun_finset_prod (u := Finset.univ) fun j _ => T.w499379.w536605 (v510590 q j) (v510590 w j) using 2 with t
    rw [w307144, w255940, Finset.prod_mul_distrib, Finset.mul_sum, Finset.sum_div, ofReal_sum, exp_sum]
    simp only [v015092, ← w238517]
    rfl
  · have : ∀ j, ∃ s : ℂ, s ^ 2 = 1 ∧ w062698 E (v510590 (w011396 a) j) θ = s • θ := fun j =>
      (T.w443008 (v510590 a j)).elim (fun h => ⟨1, by simp, h.trans (by simp)⟩) fun h => ⟨-1, by simp, h.trans (by simp)⟩
    choose s s1 hs using this
    have e : w062698 (w236842 E) (w011396 a) (w857491 θ) = (∏ j, s j) • w857491 θ := funext fun p => by
      simp only [w307144, hs, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
      rfl
    rw [e]
    exact (sq_eq_one_iff.1 (by simp [← Finset.prod_pow, s1] : (∏ j, s j) ^ 2 = 1)).imp
      (by rw [·, one_smul]) (by rw [·, neg_one_smul])
  · obtain ⟨j, -, h⟩ := Finset.prod_eq_zero_iff.1 (congrFun h fun p => x p.1)
    exact h

theorem w531433 : w799655 := by
  refine fun ι _ _ E J θ => ⟨fun x y => ⟨?_, w049976 x y⟩, w442639, fun h => ⟨w121036 h.1, fun p q => ?_⟩, w897001,
    fun k η D => ⟨mul_nonneg (Nat.cast_nonneg _) D.nonneg, fun N a w314287 => .prod _ fun j _ => D.int N (v510590 a j) w314287,
      fun σ N a w314287 => ?_, fun x => w685651 fun j => D.sup _, fun a => prod_mem fun j _ => D.mem (v510590 a j),
      D.ne.elim fun a h => ⟨fun p => a p.1, Finset.prod_ne_zero_iff.2 fun _ _ => h⟩⟩,
    fun N σ u ⟨⟨κ, e, h⟩, h'⟩ => ⟨⟨∏ _j : ι, κ, fun p => e p.1, fun a => ?_⟩, fun a b => ?_⟩⟩
  · rw [w753776, Matrix.mul_assoc]
    simp [v407895, Matrix.trace, mul_apply, dotProduct, mulVec, w427383, w343542, w277309]
  · rw [w236842, blockDiagonal_apply]
    split_ifs
    exacts [h.2 _ _, by simp]
  · rw [w857491, map_prod]
    exact w685651 fun j => D.conj σ N (v510590 a j) w314287
  · rw [w857491, map_prod, w307144, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => (h (v510590 a j)).trans (by rw [← w238517]; rfl)
  · rw [w442157, w442157, map_prod]
    exact Finset.prod_congr rfl fun j _ => (h' (v510590 a j) (v510590 b j)).trans (by rw [← w238517, ← w238517]; rfl)

end w230523
