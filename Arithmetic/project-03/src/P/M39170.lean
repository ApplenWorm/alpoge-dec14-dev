import P.M96112

namespace w595962

open w439130.w611278 Matrix

variable {g : ℕ}

noncomputable def w127730 (Z : Matrix (Fin g) (Fin g) ℂ) (p : w574215 g) : ℂ :=
  Z p.1.1 p.1.2 / if p.1.1 = p.1.2 then 2 else 1

noncomputable def w357107 (A : Matrix (Fin g) (Fin g) ℂ) : Matrix (w574215 g) (w574215 g) ℂ :=
  of fun q p => w127730 (A * w629181 p * Aᵀ) q

theorem w777421 (p : w574215 g) : (w629181 p).IsSymm := by
  simp [w629181, Matrix.IsSymm, add_comm]

theorem w062581 (p q : w574215 g) :
    w127730 (w629181 p) q = if p = q then 1 else 0 := by
  obtain ⟨⟨i, j⟩, h : i ≤ j⟩ := p
  obtain ⟨⟨k, l⟩, h' : k ≤ l⟩ := q
  simp only [w127730, w629181, Matrix.add_apply, single_apply, Subtype.mk.injEq, Prod.mk.injEq]
  split_ifs <;> first | omega | norm_num

theorem w117188 {Z : Matrix (Fin g) (Fin g) ℂ} (h : Z.IsSymm) :
    ∑ p, w127730 Z p • w629181 p = Z := by
  have key : ∀ q : w574215 g, (∑ p, w127730 Z p • w629181 p) q.1.1 q.1.2 = Z q.1.1 q.1.2 :=
    fun q => by
      have h0 : (if q.1.1 = q.1.2 then 2 else 1 : ℂ) ≠ 0 := by split_ifs <;> norm_num
      rw [← div_left_inj' h0, Matrix.sum_apply, Finset.sum_div]
      simp only [Matrix.smul_apply, smul_eq_mul, mul_div_assoc]
      change ∑ p, w127730 Z p * w127730 (w629181 p) q = w127730 Z q
      simp [w062581]
  ext i j
  rcases le_total i j with k | k
  · exact key ⟨(i, j), k⟩
  · rw [← h.apply i j, ← key ⟨(j, i), k⟩, Matrix.sum_apply, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun p _ => congrArg (w127730 Z p * ·) ((w777421 p).apply j i)

theorem w672771 (A : Matrix (Fin g) (Fin g) ℂ) (p : w574215 g) :
    ∑ q, w357107 A q p • w629181 q = A * w629181 p * Aᵀ :=
  w117188 (by simp [Matrix.IsSymm, (w777421 p).eq, Matrix.mul_assoc])

theorem w696159 (A B : Matrix (Fin g) (Fin g) ℂ) :
    w357107 (A * B) = w357107 A * w357107 B := by
  ext q p
  have : A * B * w629181 p * (A * B)ᵀ = A * (B * w629181 p * Bᵀ) * Aᵀ := by
    simp [Matrix.mul_assoc]
  rw [w357107, of_apply, this, ← w672771, Matrix.mul_sum, Matrix.sum_mul, w127730,
    Matrix.sum_apply, Finset.sum_div, mul_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, mul_div_assoc, mul_comm]
  rfl

theorem w951734 (d : Fin g → ℂ) :
    w357107 (diagonal d) = diagonal fun p => d p.1.1 * d p.1.2 := by
  ext q p
  have : w357107 (diagonal d) q p = d q.1.1 * d q.1.2 * w127730 (w629181 p) q := by
    simp only [w357107, of_apply, w127730, diagonal_transpose, mul_diagonal, diagonal_mul]
    ring
  simp [this, w062581, diagonal_apply, eq_comm]

theorem w154317 (d : Fin g → ℂ) : ∏ p : w574215 g, d p.1.1 * d p.1.2 = (∏ i, d i) ^ (g + 1) := by
  have h (f : Fin g × Fin g → ℂ) : ∏ p : w574215 g, f p.1 = ∏ i, ∏ j, if i ≤ j then f (i, j) else 1 := by
    rw [← Fintype.prod_prod_type' fun i j => if i ≤ j then f (i, j) else 1, ← Finset.prod_filter]
    exact (Finset.prod_subtype _ (by simp) f).symm
  rw [Finset.prod_mul_distrib, h fun p => d p.1, h fun p => d p.2,
    Finset.prod_comm (f := fun i j => ite (i ≤ j) (d j) 1), ← Finset.prod_mul_distrib, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  have k (j : Fin g) : ((if i ≤ j then d i else 1) * if j ≤ i then d i else 1) = d i * if i = j then d i else 1 := by
    split_ifs <;> first | omega | simp
  rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl fun j _ => k j, Finset.prod_mul_distrib]
  simp [pow_succ]

theorem w889399 (A : Matrix (Fin g) (Fin g) ℂ) : (w357107 A).det = A.det ^ (g + 1) := by
  have hd (d : Fin g → ℂ) : (w357107 (diagonal d)).det = (diagonal d).det ^ (g + 1) := by
    rw [w951734, det_diagonal, det_diagonal, w154317]
  have hm (A B : Matrix (Fin g) (Fin g) ℂ) :
      (w357107 (A * B)).det = (w357107 A).det * (w357107 B).det := by
    rw [w696159, det_mul]
  refine diagonal_transvection_induction (fun A => (w357107 A).det = A.det ^ (g + 1)) A (fun d _ => hd d)
    (fun t => ?_) fun A B hA hB => by rw [hm, hA, hB, det_mul, mul_pow]
  obtain ⟨i, j, h, c⟩ := t
  have e : diagonal (Function.update 1 i 2) * transvection i j c =
      transvection i j c * transvection i j c * diagonal (Function.update 1 i 2) := by
    rw [transvection_mul_transvection_same _ _ h]
    ext k l
    simp only [diagonal_mul, mul_diagonal, transvection, Matrix.add_apply, Matrix.one_apply, single_apply,
      Function.update_apply, Pi.one_apply]
    split_ifs <;> first | omega | ring
  have h₁ := hm (transvection i j c) (transvection i j (-c))
  rw [transvection_mul_transvection_same _ _ h, add_neg_cancel, transvection_zero, ← diagonal_one, hd] at h₁
  have h₂ : (w357107 (transvection i j c)).det ≠ 0 := left_ne_zero_of_mul (h₁.symm.trans_ne (by simp))
  have h₃ : (w357107 (diagonal (Function.update 1 i 2))).det ≠ 0 := by
    rw [hd, det_diagonal]
    exact pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun k _ => by
      rw [Function.update_apply]; split_ifs <;> simp)
  have h₄ := congrArg (fun A => (w357107 A).det) e
  simp only [hm] at h₄
  rw [mul_comm, mul_left_inj' h₃, left_eq_mul₀ h₂] at h₄
  rw [TransvectionStruct.toMatrix_mk, h₄, det_transvection_of_ne _ _ h, one_pow]

theorem w825767 (g : ℕ) : Fintype.card (w574215 g) = g * (g + 1) / 2 := by
  have h := w154317 (g := g) fun _ => 2
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← sq, ← pow_mul] at h
  have h' : 2 * Fintype.card (w574215 g) = g * (g + 1) :=
    Nat.pow_right_injective le_rfl (by exact_mod_cast h)
  omega

theorem w092718 (u : Fin g → ℂ) (p : w574215 g) :
    u ⬝ᵥ w629181 p *ᵥ u = 2 * (u p.1.1 * u p.1.2) := by
  simp only [w629181, add_mulVec, single_mulVec, dotProduct_add, one_mul]
  change u ⬝ᵥ Pi.single _ _ + u ⬝ᵥ Pi.single _ _ = _
  rw [dotProduct_single, dotProduct_single]
  ring

theorem w589939 (A : Matrix (Fin g) (Fin g) ℂ) : ∃ B : Matrix (w574215 g) (w574215 g) ℂ,
    B.det = A.det ^ (g + 1) ∧ ∀ (u : Fin g → ℂ) (p : w574215 g),
      (u ᵥ* A) p.1.1 * (u ᵥ* A) p.1.2 = ∑ q : w574215 g, u q.1.1 * u q.1.2 * B q p := by
  refine ⟨_, w889399 A, fun u p => mul_left_cancel₀ two_ne_zero ?_⟩
  rw [← w092718, ← dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, mulVec_mulVec,
    ← w672771, sum_mulVec, dotProduct_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [smul_mulVec, dotProduct_smul, w092718, smul_eq_mul]
  ring

end w595962
