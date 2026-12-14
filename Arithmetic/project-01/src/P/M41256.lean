import P.M61202
import P.M29564
import P.M15167
import P.M87177

namespace w595962

open Matrix w826873 Polynomial

open private w836993.w107785 w836993.w227578 v431334.w923518 from P.M29564

variable {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] {j : Matrix κ κ ℝ}
  {j' : Matrix κ' κ' ℝ} {E : Matrix κ κ ℤ} {E' : Matrix κ' κ' ℤ} {g h : ℕ}

omit [DecidableEq κ'] in
theorem w836993.w848485 {P : Matrix (Fin g) κ ℂ} {P' : Matrix (Fin h) κ' ℂ} (p : w836993 P j)
    (p' : w836993 P' j') {a : Matrix κ' κ ℤ} (ha : a ∈ w821198 j j') :
    ∃ T : Matrix (Fin h) (Fin g) ℂ, T * P = P' * a.map ((↑) : ℤ → ℂ) := by
  choose x hx using fun a : Fin g => p.2.2 (Pi.single a 1)
  obtain ⟨X, hX⟩ : ∃ X : Matrix κ (Fin g) ℝ, P * X.map ((↑) : ℝ → ℂ) = 1 := ⟨of fun i a => x a i, by
    ext b a
    simpa [mulVec, dotProduct, Matrix.mul_apply, Pi.single_apply, one_apply] using congrFun (hx a) b⟩
  have split : (P.map Complex.re).map ((↑) : ℝ → ℂ) + Complex.I • (P.map Complex.im).map ((↑) : ℝ → ℂ) = P := by
    ext a b
    simp [mul_comm Complex.I]
  have key {n : ℕ} (Y : Matrix (Fin n) κ ℂ) (hY : Y * j.map ((↑) : ℝ → ℂ) = Complex.I • Y) :
      Y * (X * P.map Complex.re + j * (X * P.map Complex.im)).map ((↑) : ℝ → ℂ) = Y * X.map ((↑) : ℝ → ℂ) * P := by
    rw [Matrix.map_add _ Complex.ofReal_add, Matrix.mul_add, w132942, w132942, w132942,
      ← Matrix.mul_assoc Y (j.map _), hY, Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.mul_smul, ← Matrix.mul_add,
      ← Matrix.mul_add, split, Matrix.mul_assoc]
  have one : X * P.map Complex.re + j * (X * P.map Complex.im) = 1 := p.v193183 (by
    rw [key P p.1, hX, Matrix.one_mul, Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one, Matrix.mul_one])
  refine ⟨P' * a.map ((↑) : ℤ → ℂ) * X.map ((↑) : ℝ → ℂ), ?_⟩
  rw [← key, one, Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one, Matrix.mul_one]
  rw [← w715680, Matrix.mul_assoc, ← w132942, ha, w132942, ← Matrix.mul_assoc, p'.1,
    Matrix.smul_mul]

theorem v431334.v855592 (hE : v431334 j E) (w745764 : v431334 j' E') {r : ℕ} {a : Fin r → Matrix κ' κ ℤ}
    (ha : ∀ i, a i ∈ w821198 j j') (free : ∀ x, (∀ i, (a i).map ((↑) : ℤ → ℝ) *ᵥ x = 0) → x = 0) :
    (jᵀ * E.map ((↑) : ℤ → ℝ) * (∑ i, E⁻¹ * (a i)ᵀ * E' * a i).map ((↑) : ℤ → ℝ)).PosDef := by
  have e : jᵀ * E.map ((↑) : ℤ → ℝ) * (∑ i, E⁻¹ * (a i)ᵀ * E' * a i).map ((↑) : ℤ → ℝ) =
      ∑ i, ((a i).map ((↑) : ℤ → ℝ))ᴴ * (j'ᵀ * E'.map ((↑) : ℤ → ℝ)) * (a i).map ((↑) : ℤ → ℝ) := by
    change _ * (Int.castRingHom ℝ).mapMatrix _ = _
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [conjTranspose_eq_transpose_of_trivial, ← hE.w267438 (ha i), Matrix.mul_assoc _ _ ((a i).map _),
      ← w357599]
    rfl
  rw [e]
  have w144029 (i) := w745764.positive.posSemidef.conjTranspose_mul_mul_same ((a i).map ((↑) : ℤ → ℝ))
  refine .of_dotProduct_mulVec_pos (Matrix.posSemidef_sum _ fun i _ => w144029 i).isHermitian fun x x₀ => ?_
  obtain ⟨i, hi⟩ := not_forall.1 (mt (free x) x₀)
  rw [sum_mulVec, dotProduct_sum]
  refine Finset.sum_pos' (fun i _ => (w144029 i).dotProduct_mulVec_nonneg x) ⟨i, Finset.mem_univ i, ?_⟩
  simpa only [star_mulVec, dotProduct_mulVec, vecMul_vecMul] using w745764.positive.dotProduct_mulVec_pos hi

omit [DecidableEq κ'] in
theorem v431334.w937756 (hE : v431334 j E) (alt : E'ᵀ = -E') {r : ℕ} (a : Fin r → Matrix κ' κ ℤ)
    {s : Matrix κ κ ℤ} (hs : ∑ i, E⁻¹ * (a i)ᵀ * E' * a i = s) (q : ℤ[X]) :
    ∑ i, (a i * aeval s q)ᵀ * E' * (a i * aeval s q) = E * (aeval s q * s * aeval s q) := by
  have e : E * s = ∑ i, (a i)ᵀ * (E' * a i) := by
    simp only [← hs, Finset.mul_sum, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hE.w650114]
  have symm : sᵀ * E = E * s := neg_injective (by
    rw [← mul_neg, ← hE.alternating, ← transpose_mul, e, transpose_sum, ← Finset.sum_neg_distrib]
    simp only [transpose_mul, transpose_transpose, alt, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc])
  have poly : (aeval s q)ᵀ * E = E * aeval s q := by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, transpose_add, add_mul, mul_add, hp, hq]
    | monomial n c =>
      rw [aeval_monomial, ← Algebra.smul_def, transpose_smul, transpose_pow, smul_mul_assoc, mul_smul_comm,
        ((show SemiconjBy E s sᵀ from symm.symm).pow_right n).eq]
  rw [← mul_assoc, ← mul_assoc, ← poly, mul_assoc _ E, e, Finset.mul_sum, Finset.sum_mul]
  simp only [transpose_mul, Matrix.mul_assoc]

def w527513 (t : ℕ) : ℕ := t * t * (w991189 (t * t) * t.factorial * w532063 (t * t)) ^ 2 + t

theorem w537898 : Computable w527513 := by
  have := w637368
  have : Computable w991189 := by
    unfold w991189
    fun_prop
  unfold w527513
  fun_prop

theorem w283376 : w207923 := by
  obtain ⟨H, hH, w982799⟩ := w805025
  have := w537898
  refine ⟨fun t => H (w527513 t) + t * t, by fun_prop, ?_⟩
  rintro g h t Λ W j' Ω ht ⟨hW, M, Q, w762839, hQ, hM⟩ p' span ⟨w976298, N, N₀, h₁, h₂⟩
  obtain ⟨j, p, pr⟩ := w974556 w976298
  obtain ⟨j'', p'', w634831⟩ := w974556 hW
  obtain rfl : j' = j'' := p'.v193183 (p'.1.trans p''.1.symm)
  have le : g ≤ h := by simpa [w762839] using (rank_mul_le_left Q M).trans (rank_le_width Q)
  have card : Fintype.card (Fin g ⊕ Fin g) ≤ t := by simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have card' : Fintype.card (Fin h ⊕ Fin h) ≤ t := by simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have u : IsUnit N.det := isUnit_iff_ne_zero.2 N₀
  obtain ⟨A, hA, w053395⟩ := w836993.w227578 p' p (T := N⁻¹ * Q) fun m => w030019.1 (h₁ _ (by
    rw [mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ u]
    exact hQ _ (w030019.2 ⟨m, rfl⟩)))
  obtain ⟨B, hB, w635617⟩ := w836993.w227578 p p' (T := M * (t.factorial • N)) fun m => w030019.1 (by
    rw [← mulVec_mulVec, smul_mulVec]
    exact (hM _).1 (h₂ _ (w030019.2 ⟨m, rfl⟩)))
  obtain ⟨r, hr, a, ha, short, free⟩ := pr.w124169 w634831 (v431334.w923518 w634831 card' span)
    (Nat.factorial_ne_zero _) t.factorial_ne_zero (Nat.mul_le_mul card card') w053395 w635617 (w836993.w107785 p (by
      have c : (t.factorial • (1 : Matrix (v589840 g) (v589840 g) ℤ)).map ((↑) : ℤ → ℂ) = t.factorial • 1 :=
        (map_nsmul (Int.castRingHom ℂ).mapMatrix _ 1).trans (by rw [map_one])
      rw [w357599, ← Matrix.mul_assoc, hA, Matrix.mul_assoc, hB, c, ← Matrix.mul_assoc, Matrix.mul_assoc N⁻¹,
        ← Matrix.mul_assoc Q, w762839, Matrix.one_mul, Matrix.mul_smul, nonsing_inv_mul _ u, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]))
  obtain ⟨r', q, hr', hq⟩ := w982799 _ _ _ (w527513 t) (card.trans le_add_self) pr.positive
    (pr.v855592 w634831 ha free) (by
      rw [trace_sum, w527513]
      refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => short i).trans ?_
      rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact_mod_cast le_add_right (Nat.mul_le_mul_right _ hr))
  have mem : ∑ i, (-J (Fin g) ℤ)⁻¹ * (a i)ᵀ * -J (Fin h) ℤ * a i ∈ w731685 j := w610503.1
    (sum_mem fun i _ => w660603 (pr.w181385 w634831 (ha i)) (ha i))
  have pull := pr.w937756 w634831.alternating a rfl
  generalize ∑ i, (-J (Fin g) ℤ)⁻¹ * (a i)ᵀ * -J (Fin h) ℤ * a i = s at hq mem pull
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial (le_self_add (a := H (w527513 t)) (b := t * t))
  let Φ (x : Fin r' × Fin r) := c • (a x.2 * aeval s (q x.1))
  choose T hT using fun x => p.w848485 p' (a := Φ x) (nsmul_mem (w660603 (ha _)
    (w610503.2 (by
      rw [aeval_eq_sum_range]
      exact sum_mem fun i _ => zsmul_mem (pow_mem mem i) _))) c)
  refine ⟨r' * r, (Nat.mul_le_mul hr' (hr.trans (Nat.self_le_factorial _))).trans
    (Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add _ _)),
    T ∘ finProdFinEquiv.symm, Φ ∘ finProdFinEquiv.symm, fun i => hT _,
    (finProdFinEquiv.symm.sum_comp fun x => (Φ x)ᵀ * J (Fin h) ℤ * Φ x).trans ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Finset.sum_neg_distrib, neg_inj] at pull
  simp only [Φ, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← Finset.smul_sum, pull, ← Finset.mul_sum, hq, hc,
    mul_one, smul_smul]
  congr 1
  ring

end w595962
