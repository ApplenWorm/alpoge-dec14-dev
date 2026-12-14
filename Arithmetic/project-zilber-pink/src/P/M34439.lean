import Mathlib

set_option autoImplicit false
noncomputable section
namespace w175273.v074069.w886607
open Matrix

theorem w594090 {M : Type} [CommMonoid M] {G : ℕ} (f : Fin G → Fin G → M) (h : ∀ i j, f i j = f j i) :
    (∏ p : {p : Fin G × Fin G // p.1 ≤ p.2}, f p.1.1 p.1.2) ^ 2 = (∏ i, ∏ j, f i j) * ∏ i, f i i := by
  have e : ∏ p : {p : Fin G × Fin G // p.1 ≤ p.2}, f p.1.1 p.1.2 = ∏ i, ∏ j, if i ≤ j then f i j else 1 := by
    rw [← Finset.prod_subtype (Finset.univ.filter fun p : Fin G × Fin G => p.1 ≤ p.2) (by simp) fun p => f p.1 p.2,
      Finset.prod_filter, Fintype.prod_prod_type]
  rw [sq, e]
  nth_rw 2 [Finset.prod_comm]
  simp only [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Fintype.prod_ite_eq i (f i), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with l | rfl | l
  · rw [if_pos l.le, if_neg l.not_ge, if_neg l.ne]
  · simp
  · rw [if_neg l.not_ge, if_pos l.le, if_neg l.ne', mul_comm, h]
abbrev w599178 (G : ℕ) := Matrix (Fin G) (Fin G) ℂ
theorem w241018 {G N : ℕ} (l : w599178 G →ₗ[ℂ] Fin N → ℂ) (l' : (Fin N → ℂ) →ₗ[ℂ] w599178 G) (h1 : ∀ w, l (l' w) = w ∧ (l' w).IsSymm)
    (h2 : ∀ S : w599178 G, S.IsSymm → l' (l S) = S) : N = G * (G + 1) / 2 ∧
      ∀ d : w599178 G, (of fun i => l (dᵀ * l' (Pi.single i 1) * d)).det ^ 2 = d.det ^ (2 * (G + 1)) := by
  let co : w599178 G →ₗ[ℂ] {p : Fin G × Fin G // p.1 ≤ p.2} → ℂ := ⟨⟨fun S p => S p.1.1 p.1.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let w419095 : ({p : Fin G × Fin G // p.1 ≤ p.2} → ℂ) →ₗ[ℂ] w599178 G :=
    ⟨⟨fun w => of fun i j => w ⟨(min i j, max i j), min_le_max⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have sc : ∀ S : w599178 G, S.IsSymm → w419095 (co S) = S := fun S s => Matrix.ext fun i j => show S (min i j) (max i j) = _ by
    rcases le_total i j with q | q
    · rw [min_eq_left q, max_eq_right q]
    · rw [min_eq_right q, max_eq_left q, s.apply]
  let E : _ ≃ₗ[ℂ] _ := LinearEquiv.ofLinear (l ∘ₗ w419095) (co ∘ₗ l') (LinearMap.ext fun v => (congrArg l (sc _ (h1 v).2)).trans (h1 v).1)
    (LinearMap.ext fun w => (congrArg co (h2 (w419095 w) (IsSymm.ext fun i j => congrArg w (Subtype.ext (Prod.ext (min_comm _ _)
      (max_comm _ _)))))).trans (funext fun p => congrArg w (Subtype.ext (Prod.ext (min_eq_left p.2) (max_eq_right p.2)))))
  let f : w599178 G → (Fin N → ℂ) →ₗ[ℂ] Fin N → ℂ := fun d => l ∘ₗ LinearMap.mulRight ℂ d ∘ₗ LinearMap.mulLeft ℂ dᵀ ∘ₗ l'
  have s : ∀ (d : w599178 G) v, (dᵀ * l' v * d).IsSymm := fun d v => by
    rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, (h1 v).2.eq, mul_assoc]
  have mu : ∀ d e, (f (d * e)).det = (f d).det * (f e).det := fun d e => by
    rw [mul_comm, ← LinearMap.det_comp]
    exact congrArg _ (LinearMap.ext fun v => congrArg l (show _ * l' v * _ = eᵀ * l' (l (dᵀ * l' v * d)) * e by
      rw [h2 _ (s d v)]; simp only [transpose_mul, mul_assoc]))
  have w845117 : ∀ d, (f (diagonal d)).det ^ 2 = (diagonal d).det ^ (2 * (G + 1)) := fun d => by
    rw [show f (diagonal d) = E.toLinearMap ∘ₗ toLin' (diagonal fun p : {p : Fin G × Fin G // p.1 ≤ p.2} => d p.1.1 * d p.1.2) ∘ₗ
      E.symm.toLinearMap from LinearMap.ext fun v => congrArg l ((sc _ (s (diagonal d) v)).symm.trans (congrArg w419095 (funext fun p =>
        ((show ((diagonal d)ᵀ * l' v * diagonal d) p.1.1 p.1.2 = _ by
          rw [diagonal_transpose, mul_diagonal, diagonal_mul, mul_right_comm]; rfl).trans (mulVec_diagonal _ (co (l' v)) p).symm)))),
      LinearMap.det_conj, LinearMap.det_toLin', det_diagonal, w594090 (fun i j => d i * d j) fun _ _ => mul_comm _ _, det_diagonal]
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, Finset.prod_pow]
    ring
  have nz : ∀ d, (∀ i, d i ≠ 0) → (f (diagonal d)).det ≠ 0 := fun d z => ne_zero_pow two_ne_zero
    ((w845117 d).trans_ne (pow_ne_zero _ (det_diagonal.trans_ne (Finset.prod_ne_zero_iff.2 fun i _ => z i))))
  refine ⟨?_, fun d => ?_⟩
  · have a := E.finrank_eq
    have b := w594090 (G := G) (fun _ _ => 2) fun _ _ => rfl
    simp only [Finset.prod_const, Finset.card_fin, Finset.card_univ, Fintype.card_fin, ← pow_mul, ← pow_add] at b
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fin_fun] at a
    rw [mul_add_one, ← Nat.pow_right_injective le_rfl b, a, Nat.mul_div_cancel _ two_pos]
  rw [← det_transpose, show (of fun i => l (dᵀ * l' (Pi.single i 1) * d))ᵀ = LinearMap.toMatrix' (f d) from
    Matrix.ext fun i j => (LinearMap.toMatrix'_apply (f d) i j).symm, LinearMap.det_toMatrix']
  refine diagonal_transvection_induction (fun d => (f d).det ^ 2 = d.det ^ (2 * (G + 1))) d (fun d _ => w845117 d) ?_ fun a b u v => by
    rw [mu, det_mul, mul_pow, mul_pow, u, v]
  rintro ⟨i, j, q, c⟩
  have t0 := mu (transvection i j c) (transvection i j (-c))
  rw [transvection_mul_transvection_same _ _ q, add_neg_cancel, transvection_zero] at t0
  have t1 := mu (diagonal (Function.update 1 i 2)) (transvection i j c)
  rw [show diagonal (Function.update 1 i 2) * transvection i j c = transvection i j c * transvection i j c * diagonal (Function.update 1 i 2) by
    rw [transvection_mul_transvection_same _ _ q, transvection, transvection, mul_add, add_mul, mul_one, one_mul]
    congr 1
    ext a b
    rw [diagonal_mul, mul_diagonal]
    by_cases z : i = a ∧ j = b
    · obtain ⟨rfl, rfl⟩ := z
      simp [q.symm, two_mul]
    · simp [single_apply_of_ne _ _ _ _ _ z], mu, mu] at t1
  have := (mul_eq_left₀ (left_ne_zero_of_mul (t0.symm.trans_ne (nz _ fun _ => one_ne_zero)))).1
    (mul_right_cancel₀ (nz _ fun k => by by_cases e : k = i <;> simp [e]) (t1.trans (mul_comm _ _)))
  rw [TransvectionStruct.det, one_pow, TransvectionStruct.toMatrix_mk, this, one_pow]
theorem w098123 {G : ℕ} {Y : Matrix (Fin G) (Fin G) ℝ} (h : Y.PosDef) {X : ℝ} (x : 0 < X) (e : ∑ i, ∑ j, |Y⁻¹ i j| ≤ X) (m : Fin G → ℝ) :
    m ⬝ᵥ m ≤ X * (m ⬝ᵥ Y *ᵥ m) := by
  have u := (isUnit_iff_isUnit_det _).1 h.isUnit
  have a : ∀ i, m i * m i ≤ m ⬝ᵥ m := fun i => Finset.single_le_sum (fun i _ => mul_self_nonneg (m i)) (Finset.mem_univ i)
  have b : (Y⁻¹ *ᵥ m) ⬝ᵥ m ≤ X * (m ⬝ᵥ m) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right e (Finset.sum_nonneg fun i _ => mul_self_nonneg (m i)))
    rw [dotProduct, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mulVec, dotProduct, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => (mul_assoc _ _ _).trans_le ((le_abs_self _).trans ((abs_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg _))))
    · change -(m ⬝ᵥ m) ≤ _; nlinarith [a i, a j, sq_nonneg (m i + m j)]
    · change _ ≤ m ⬝ᵥ m; nlinarith [a i, a j, sq_nonneg (m i - m j)]
  have c := h.posSemidef.dotProduct_mulVec_nonneg (X • m - Y⁻¹ *ᵥ m)
  have d : (Y⁻¹ *ᵥ m) ⬝ᵥ Y *ᵥ m = m ⬝ᵥ m := by
    rw [dotProduct_mulVec, ← mulVec_transpose, show Yᵀ = Y from h.1, mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]
  rw [star_trivial, mulVec_sub, mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec, mulVec_smul] at c
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, d] at c
  exact le_of_mul_le_mul_left (by linarith) x

end w175273.v074069.w886607
