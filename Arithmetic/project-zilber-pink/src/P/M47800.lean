import P.M73942

set_option autoImplicit false
noncomputable section
namespace w581521.w817237
open Matrix Finset w581521.L
variable {n : ℕ} {Q A A' : Matrix (Fin n) (Fin n) ℝ}

theorem w126507 {R : Type} [CommRing R] (A B : Matrix (Fin n) (Fin n) R) (u v : Fin n → R) :
    (A *ᵥ u) ⬝ᵥ B *ᵥ v = u ⬝ᵥ (Aᵀ * B) *ᵥ v := by rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec]
theorem v179057 (a : Aᵀ * Q = Q * A') (u v : Fin n → ℝ) : (A *ᵥ u) ⬝ᵥ Q *ᵥ v = u ⬝ᵥ Q *ᵥ A' *ᵥ v := by rw [w126507, a, mulVec_mulVec]
theorem w111197 (h : Q.PosDef) : ∃ N : Seminorm ℝ (Fin n → ℝ), (∀ v, N v ^ 2 = v ⬝ᵥ Q *ᵥ v) ∧ (∀ u v, |u ⬝ᵥ Q *ᵥ v| ≤ N u * N v) ∧
    ∀ A A', Aᵀ * Q = Q * A' → (∀ v, N (A' *ᵥ v) ^ 2 ≤ (A' * A).trace * N v ^ 2) ∧
      ((∀ v, N (A *ᵥ v) ≤ N v) → (A' * A).trace ≤ n) := by
  obtain ⟨P, P', -, e, rfl, -⟩ := w450089 h (T := 1) (by simp)
  have e' := mul_eq_one_comm.1 e
  have q : ∀ u v, u ⬝ᵥ (P'ᵀ * P') *ᵥ v = (P' *ᵥ u) ⬝ᵥ P' *ᵥ v := fun u v => (w126507 _ _ _ _).symm
  let ι := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap ∘ₗ mulVecLin P'
  have i : ∀ u v, u ⬝ᵥ (P'ᵀ * P') *ᵥ v = inner ℝ (ι u) (ι v) := fun u v => by
    rw [q, dotProduct_comm]; exact (EuclideanSpace.inner_eq_star_dotProduct (ι u) (ι v)).symm
  obtain ⟨N, n1, w570428⟩ : ∃ N : Seminorm ℝ (Fin n → ℝ), (∀ v, N v ^ 2 = v ⬝ᵥ (P'ᵀ * P') *ᵥ v) ∧
      ∀ u v, |u ⬝ᵥ (P'ᵀ * P') *ᵥ v| ≤ N u * N v := ⟨(normSeminorm ℝ _).comp ι, fun v => by
    rw [i, real_inner_self_eq_norm_sq]; rfl, fun u v => i u v ▸ abs_real_inner_le_norm _ _⟩
  have w : ∀ j v, (P *ᵥ Pi.single j 1) ⬝ᵥ (P'ᵀ * P') *ᵥ v = (P' *ᵥ v) j := fun j v => by
    rw [q, mulVec_mulVec, e', one_mulVec, single_one_dotProduct]
  refine ⟨N, n1, w570428, fun A A' a => ?_⟩
  have t : (A' * A).trace = ∑ j, N (A *ᵥ P *ᵥ Pi.single j 1) ^ 2 := by
    rw [← mul_one (A' * A), ← e, ← mul_assoc, trace_mul_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [n1, v179057 a, w, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_single_one]
    simp only [mul_assoc]; rfl
  rw [t]
  refine ⟨fun v => ?_, fun l => (sum_le_card_nsmul _ _ 1 fun j _ => ?_).trans (by simp)⟩
  · rw [n1, q, sum_mul]
    refine sum_le_sum fun j _ => ?_
    rw [← w, ← v179057 a, ← sq, ← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (w570428 _ _) 2
  · refine (pow_le_pow_left₀ (apply_nonneg _ _) (l _) 2).trans_eq ?_
    rw [n1, w, mulVec_mulVec, e', one_mulVec, Pi.single_eq_same]

theorem w557745 (h : Q.PosDef) (W : Submodule ℂ (Fin n → ℂ)) : ∃ β : (Fin (Module.finrank ℂ W) → ℂ) →L[ℂ] (Fin n → ℂ),
    (∀ ξ, ξ ∈ Set.range β ↔ ξ ∈ W) ∧ ∀ a, ‖a‖ ^ 2 ≤ ‖star (β a) ⬝ᵥ Q.map Complex.ofReal *ᵥ β a‖ ∧
      ‖star (β a) ⬝ᵥ Q.map Complex.ofReal *ᵥ β a‖ ≤ n * ‖a‖ ^ 2 := by
  obtain ⟨P, P', -, e, rfl, -⟩ := w450089 h (T := 1) (by simp)
  let φ := (Complex.ofRealHom.mapMatrix : Matrix (Fin n) (Fin n) ℝ →+* Matrix (Fin n) (Fin n) ℂ)
  have e1 : φ P * φ P' = 1 := by rw [← map_mul, e, map_one]
  let ι := (toLin'OfInv e1 (mul_eq_one_comm.1 e1)).trans (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm
  have i : ∀ v, ‖star v ⬝ᵥ (P'ᵀ * P').map Complex.ofReal *ᵥ v‖ = ‖ι v‖ ^ 2 := fun v => by
    rw [show (P'ᵀ * P').map Complex.ofReal = (φ P')ᴴ * φ P' from (map_mul φ _ _).trans (congrArg (· * _)
      (Matrix.ext fun _ _ => (Complex.conj_ofReal _).symm)), ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, dotProduct_comm]
    refine (congrArg norm (EuclideanSpace.inner_eq_star_dotProduct (ι v) (ι v)).symm).trans ?_
    rw [inner_self_eq_norm_sq_to_K]; simp
  let b := (stdOrthonormalBasis ℂ (W.map ι.toLinearMap)).reindex (finCongr (ι.finrank_map_eq W))
  let E := ((WithLp.linearEquiv 2 ℂ _).symm.trans b.repr.symm.toLinearEquiv).trans (ι.submoduleMap W).symm
  refine ⟨LinearMap.toContinuousLinearMap (W.subtype ∘ₗ E.toLinearMap), fun ξ => ⟨fun ⟨a, q⟩ => q ▸ (E a).2, fun m =>
    ⟨E.symm ⟨ξ, m⟩, congrArg Subtype.val (E.apply_symm_apply _)⟩⟩, fun a => ?_⟩
  have : ‖ι (E a)‖ ^ 2 = ∑ j, ‖a j‖ ^ 2 := by
    rw [show ι (E a) = (b.repr.symm (WithLp.toLp 2 a)).1 from ι.apply_symm_apply _, Submodule.norm_coe, b.repr.symm.norm_map,
      EuclideanSpace.norm_sq_eq]
  rw [i]
  refine ⟨le_of_le_of_eq ((Real.le_sqrt (norm_nonneg a) (by positivity)).1 ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
    fun j => Real.le_sqrt_of_sq_le (single_le_sum (f := fun j => ‖a j‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)))) this.symm,
    this.trans_le ((sum_le_card_nsmul _ _ (‖a‖ ^ 2) fun j _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm a j) 2).trans ?_)⟩
  rw [nsmul_eq_mul, card_fin]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (W.finrank_le.trans (by simp))) (sq_nonneg _)

theorem v844016 {ι : Type} (s : Finset ι) {r : ι → ℝ} (h : ∀ a, 0 ≤ r a) : 1 + ∑ a ∈ s, r a ≤ ∏ a ∈ s, (1 + r a) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [sum_cons, prod_cons]
    nlinarith [mul_le_mul_of_nonneg_left ih (h a), mul_nonneg (h a) (sum_nonneg fun b (_ : b ∈ s) => h b)]
theorem w057762 {s c : ℕ} {u p κ : Fin s → ℝ} (h : ∀ a, 0 < u a ∧ 0 ≤ p a ∧ u a * (1 + p a) = 1 ∧ 2 ≤ κ a) (hc : 8 * ∑ a, κ a < c)
    {q : ℝ} (hq : q = ∑ a, 4 * p a * (1 + 2 * p a) * κ a) : (0 < ∏ a, u a ^ κ a ∧ (∏ a, u a ^ κ a) * (1 + q / c) ≤ 1 ∧
      1 ≤ (∏ a, u a ^ κ a) * (1 + q) ^ c) ∧ q ≤ 2 * (∑ a, 2 * p a * κ a) + (∑ a, 2 * p a * κ a) ^ 2 := by
  have w450000 : ∀ a, 0 ≤ κ a := fun a => zero_le_two.trans (h a).2.2.2
  have s0 := sum_nonneg fun a (_ : a ∈ univ) => w450000 a
  have t0 : ∀ a ∈ univ, 0 ≤ 4 * p a * (1 + 2 * p a) * κ a := fun a _ => by have := (h a).2.1; have := w450000 a; positivity
  have q0 : 0 ≤ q := hq ▸ sum_nonneg t0
  have p0 := prod_pos fun a (_ : a ∈ univ) => Real.rpow_pos_of_pos (h a).1 (κ a)
  refine ⟨⟨p0, ?_, ?_⟩, ?_⟩
  · have : q / c ≤ ∑ a, p a * (1 + p a) := by
      rw [div_le_iff₀ (by linarith), sum_mul, hq]
      refine sum_le_sum fun a m => ?_
      have := single_le_sum (fun a _ => w450000 a) m
      have := (h a).2.1
      nlinarith [mul_nonneg this (w450000 a), mul_le_mul_of_nonneg_left (show 8 * κ a ≤ c by linarith)
        (show 0 ≤ p a * (1 + p a) by positivity)]
    refine (mul_le_mul_of_nonneg_left ((add_le_add le_rfl this).trans (v844016 _ fun a => by
      have := (h a).2.1; positivity)) p0.le).trans ?_
    rw [← prod_mul_distrib]
    refine prod_le_one₀ (fun a _ => by have := (h a).2.1; have := (h a).1; positivity) fun a _ => ?_
    obtain ⟨a1, a2, a3, w560602⟩ := h a
    have := Real.rpow_le_rpow_of_exponent_ge a1 (by nlinarith [mul_nonneg a1.le a2]) w560602
    rw [Real.rpow_two] at this
    calc _ ≤ u a ^ 2 * (1 + p a) ^ 2 := by gcongr; nlinarith
      _ = 1 := by rw [← mul_pow, a3, one_pow]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.rpow_natCast _ c ▸ Real.rpow_le_rpow_of_exponent_le (y := ∑ a, κ a)
      (le_add_of_nonneg_right q0) (by linarith)) p0.le)
    rw [Real.rpow_sum_of_pos (by linarith), ← prod_mul_distrib]
    refine le_trans (by simp) (prod_le_prod₀ (f := fun _ => 1) (fun _ _ => zero_le_one) fun a m => ?_)
    obtain ⟨a1, a2, a3, w560602⟩ := h a
    rw [← Real.mul_rpow a1.le (by linarith)]
    have := (single_le_sum t0 m).trans hq.ge
    have l : p a ≤ q := by nlinarith [mul_nonneg (mul_nonneg a2 a2) (w450000 a), mul_le_mul_of_nonneg_left w560602 a2]
    exact Real.one_le_rpow (a3.ge.trans (by gcongr)) (w450000 a)
  · refine le_trans ?_ (add_le_add le_rfl (sum_sq_le_sq_sum_of_nonneg fun a _ => by have := (h a).2.1; have := w450000 a; positivity))
    rw [hq, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun a _ => by nlinarith [mul_le_mul_of_nonneg_left (h a).2.2.2 (mul_nonneg (sq_nonneg (p a)) (w450000 a))]
end w581521.w817237
