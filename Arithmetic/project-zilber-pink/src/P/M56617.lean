import P.M58639
import P.M66035
import P.M70634
import P.M96409
import P.M57080

set_option autoImplicit false
set_option pp.deepTerms false
set_option pp.deepTerms.threshold 6
set_option pp.maxSteps 400
noncomputable section
namespace w581521.w926680.U
open Matrix Complex
open w810138 (w300491 v460876 w613553 w499241 w040329 w805591 w073643 toR w238469 w550940 w465531 w814766 w814753 v354052)
open w810138.w994896 (v708981)
variable {g M : ℕ} {τ : w300491 g} {S : Matrix (w613553 g) (Fin g) ℝ} {β : ℝ}

def w435135 (S : Matrix (w613553 g) (Fin g) ℝ) : Prop := Sᵀ * J (Fin g) ℝ * S = 0 ∧ Function.Injective S.mulVec ∧
  ∃ Z : Matrix (w613553 g) (Fin g) ℤ, S = Z.map (Int.castRingHom ℝ)
def w354531 (τ : w300491 g) (S : Matrix (w613553 g) (Fin g) ℝ) : ℝ := (Sᵀ * w814766 τ * S).det
def w044465 (τ : w300491 g) (S : Matrix (w613553 g) (Fin g) ℝ) : ℂ := (w805591 τ * S.map ofReal).det
def v885041 (M : ℕ) (τ : w300491 g) : ℝ := (‖w814753 M τ‖ ^ 2) ^ 2 * (τ.map im).det

theorem w923417 (τ : w300491 g) : τ = v708981 (τ.map re) + I • v708981 (τ.map im) :=
  Matrix.ext fun i j => (re_add_im (τ i j)).symm.trans (congrArg _ (mul_comm _ _))
theorem w648733 (h : τ ∈ w499241 g) (l : Sᵀ * J (Fin g) ℝ * S = 0) : w354531 τ S * (τ.map im).det = ‖w044465 τ S‖ ^ 2 := by
  have u := h.2.det_pos.ne'.isUnit
  have w223984 := mul_nonsing_inv _ u
  have y2 := nonsing_inv_mul _ u
  have w986635 : (τ.map re)ᵀ = τ.map re := h.1.map _
  have w419095 : (τ.map im)ᵀ = τ.map im := h.1.map _
  have e := w923417 τ
  rw [w354531, w044465, w814766, w040329, ← fromRows_toRows S, w805591, fromRows_map, fromCols_mul_fromRows]
  rw [← fromRows_toRows S] at l
  generalize τ.map re = X, τ.map im = Y, S.toRows₁ = A, S.toRows₂ = B at *
  generalize Y⁻¹ = Z at *
  simp only [transpose_fromRows, J, fromBlocks_multiply, fromBlocks_neg, fromCols_mul_fromBlocks, fromCols_mul_fromRows, Matrix.mul_zero,
    Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, Matrix.neg_mul, Matrix.mul_neg, zero_add, add_zero, neg_neg] at l ⊢
  have e1 : A.map ofReal + -(τ * B.map ofReal) = v708981 (A - X * B) - I • v708981 (Y * B) := by
    rw [e, map_sub, map_mul, map_mul, add_mul, smul_mul_assoc]
    exact (sub_eq_add_neg _ _).symm.trans (sub_sub _ _ _).symm
  have e2 : ∀ a b : Matrix (Fin g) (Fin g) ℝ, (v708981 a - I • v708981 b)ᴴ = v708981 aᵀ + I • v708981 bᵀ := fun a b =>
    Matrix.ext fun i j => by simp [w810138.w994896.w399747]
  have w694113 : ∀ a b d e : Matrix (Fin g) (Fin g) ℝ, (v708981 a + I • v708981 b) * v708981 Z * (v708981 d - I • v708981 e) =
      v708981 (a * Z * d + b * Z * e) + I • v708981 (b * Z * d - a * Z * e) := fun a b d e => by
    simp only [map_add, map_sub, map_mul, add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul, I_mul_I,
      neg_smul, one_smul]
    abel
  have w033666 := congrArg det (w694113 (A - X * B)ᵀ (Y * B)ᵀ (A - X * B) (Y * B))
  have d : ∀ a : Matrix (Fin g) (Fin g) ℝ, (v708981 a).det = (a.det : ℝ) := fun a => (ofRealHom.map_det a).symm
  rw [← e2, det_mul, det_mul, det_conjTranspose, mul_right_comm, ← e1, transpose_sub, transpose_mul, transpose_mul, w986635, w419095,
    mul_assoc Bᵀ Y, w223984, mul_assoc _ Z (Y * B), ← mul_assoc Z, y2, show Bᵀ * 1 * (A - X * B) - (Aᵀ - Bᵀ * X) * (1 * B) = 0 by
      rw [← l]; simp only [mul_sub, sub_mul, mul_one, one_mul, mul_assoc]; abel, map_zero, smul_zero, add_zero, d, d, show star _ * _ = _ from conj_mul' _] at w033666
  rw [← mul_one (_ ^ 2), ← det_one (n := Fin g), ← y2, det_mul Z, ← mul_assoc (_ ^ 2), show _ * Z.det = _ by exact_mod_cast w033666]
  congr 2
  clear * -
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg,
    Matrix.neg_mul, Matrix.zero_mul, Matrix.mul_zero, neg_zero, zero_mul, mul_zero]
  abel

theorem w323468 (h : τ ∈ w499241 g) (l : w435135 S) : 0 < w354531 τ S :=
  (((w550940 g).1 τ h).2.2.1.conjTranspose_mul_mul_same l.2.1).det_pos

theorem low (h : τ ∈ w499241 g) (l : w435135 S) (w277002 : 0 < β) (b : ∀ i j, |(w040329 τ * J (Fin g) ℝ) i j| ≤ β) :
    1 ≤ ((Fintype.card (w613553 g) ^ 2 + 1) * β) ^ g * w354531 τ S := by
  obtain ⟨a1, -, a2, -⟩ := (w550940 g).1 τ h
  obtain ⟨t, ht⟩ : ∃ t, t = (Fintype.card (w613553 g) ^ 2 + 1) * β := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; positivity
  have e : w814766 τ * (w040329 τ * J (Fin g) ℝ) = -1 := by rw [w814766, neg_mul, mul_assoc, ← mul_assoc (w040329 τ), a1, neg_one_mul, mul_neg, neg_neg, J_squared]
  generalize w040329 τ * J (Fin g) ℝ = N at b e
  have w603763 : (t • w814766 τ - 1).PosSemidef := .of_dotProduct_mulVec_nonneg ((a2.smul t0).1.sub isHermitian_one) fun v => by
    have w450000 : ∀ i, v i * v i ≤ v ⬝ᵥ v := fun i => Finset.single_le_sum (f := fun i => v i * v i) (fun _ _ => mul_self_nonneg _)
      (Finset.mem_univ i)
    have w456038 : -((N *ᵥ v) ⬝ᵥ v) ≤ Fintype.card (w613553 g) • Fintype.card (w613553 g) • (β * v ⬝ᵥ v) := by
      simp only [dotProduct, mulVec, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_card_nsmul _ _ _ fun i _ => Finset.sum_le_card_nsmul _ _ _ fun j _ => (neg_le_abs _).trans ?_
      rw [mul_assoc, abs_mul]
      exact mul_le_mul (b i j) (abs_le.2 ⟨by nlinarith [w450000 i, w450000 j, sq_nonneg (v i + v j)], by
        nlinarith [w450000 i, w450000 j, sq_nonneg (v i - v j)]⟩ : _ ≤ v ⬝ᵥ v) (abs_nonneg _) w277002.le
    have w475049 := a2.posSemidef.dotProduct_mulVec_nonneg (t • v + N *ᵥ v)
    have w303567 : (N *ᵥ v) ⬝ᵥ w814766 τ *ᵥ v = -(v ⬝ᵥ v) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, show (w814766 τ)ᵀ = w814766 τ from a2.1, mulVec_mulVec, e, neg_mulVec, one_mulVec, neg_dotProduct]
    have w824431 : 0 ≤ β * v ⬝ᵥ v := mul_nonneg w277002.le (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    simp only [star_trivial, mulVec_add, mulVec_smul, mulVec_mulVec, e, neg_mulVec, one_mulVec, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, dotProduct_neg, w303567, smul_eq_mul, sub_mulVec, smul_mulVec, dotProduct_sub, nsmul_eq_mul] at w456038 w475049 ⊢
    refine le_of_mul_le_mul_left ?_ t0
    have : t * v ⬝ᵥ v = _ := congrArg (· * v ⬝ᵥ v) ht
    linarith
  obtain ⟨-, i, Z, rfl⟩ := l
  have p := PosDef.one.conjTranspose_mul_mul_same i
  have k := (w898995 _ _ p (w603763.conjTranspose_mul_mul_same (Z.map (Int.castRingHom ℝ)))).1
  rw [← Matrix.add_mul, ← Matrix.mul_add, add_sub_cancel, Matrix.mul_smul, Matrix.smul_mul, det_smul, Fintype.card_fin, ht] at k
  refine le_trans ?_ k
  replace p := p.det_pos
  rw [Matrix.mul_one, conjTranspose_eq_transpose_of_trivial, ← transpose_map, ← Matrix.map_mul, ← RingHom.mapMatrix_apply,
    ← RingHom.map_det, eq_intCast] at p ⊢
  exact_mod_cast p

theorem w244501 {c : ℝ} (c0 : 0 < c) : ∃ ε > 0, ∀ (τ : w300491 g) S, v354052 c τ → w435135 S → ε ≤ w354531 τ S * (τ.map im).det := by
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (c * c) • (1 : Matrix (Fin g) (Fin g) ℝ) := ⟨_, rfl⟩
  have p : Y.PosDef := hY ▸ PosDef.one.smul (mul_pos c0 c0)
  obtain ⟨β, hβ⟩ := (isCompact_closedBall (0 : Fin g → Fin g → ℝ) (1 / 2)).exists_bound_of_continuousOn
    (f := fun X => of.symm (fromBlocks (of X * Y⁻¹) (-(Y + of X * Y⁻¹ * of X)) Y⁻¹ (-(Y⁻¹ * of X)) * J (Fin g) ℝ))
    (Continuous.continuousOn (show Continuous fun X : Matrix (Fin g) (Fin g) ℝ =>
      fromBlocks (X * Y⁻¹) (-(Y + X * Y⁻¹ * X)) Y⁻¹ (-(Y⁻¹ * X)) * J (Fin g) ℝ by fun_prop))
  refine ⟨Y.det / ((Fintype.card (w613553 g) ^ 2 + 1) * (|β| + 1)) ^ g, div_pos p.det_pos (by positivity), fun τ S r l => ?_⟩
  have w603763 : (τ.map im - Y).PosSemidef := .of_dotProduct_mulVec_nonneg (r.1.2.1.sub p.1) fun v => by
    rw [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg, hY, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, mul_assoc,
      dotProduct, Finset.mul_sum]
    exact le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => mul_le_mul (r.2.1 i) (pow_two _).ge (mul_self_nonneg _)
      (c0.le.trans (r.2.1 i))) c0.le) (r.2.2.2.1 v)
  let σ : ℂ → w300491 g := fun ζ => v708981 (τ.map re) + I • v708981 Y + ζ • v708981 (τ.map im - Y)
  have s1 : ∀ ζ, (σ ζ).map im = Y + ζ.im • (τ.map im - Y) := fun ζ => Matrix.ext fun i j => by simp [σ, w810138.w994896.w399747, -map_sub]
  have s2 : ∀ ζ : ℂ, 0 ≤ ζ.im → σ ζ ∈ w499241 g := fun ζ z => ⟨(((r.1.1.map _).map _).add ((IsSymm.map p.1 _).smul _)).add
    ((IsSymm.map w603763.1 _).smul _), s1 ζ ▸ p.add_posSemidef (w603763.smul z)⟩
  obtain ⟨q, -, hq⟩ := H.w881399 (w805591 (σ 0) * S.map ofReal) (fromCols 0 (-v708981 (τ.map im - Y)) * S.map ofReal) 0
  replace hq : ∀ ζ, q.eval ζ = w044465 (σ ζ) S := fun ζ => by
    have : w805591 (σ ζ) = w805591 (σ 0) + ζ • fromCols 0 (-v708981 (τ.map im - Y)) := by
      ext i (j | j) <;> simp [w805591, σ, -map_sub, add_comm]
    rw [hq, w044465, this, Matrix.add_mul, Matrix.smul_mul, smul_zero, add_zero]
    rfl
  have k := w964983.Y.mono q fun ζ z o => (mul_pos (w323468 (s2 ζ z) l) (s2 ζ z).2.det_pos).ne' (by rw [w648733 (s2 ζ z) l.1, ← hq, o]; simp)
  have w624511 := s1 0
  rw [zero_im, zero_smul, add_zero] at w624511
  rw [hq, hq, show σ I = τ by simp only [σ, map_sub, smul_sub, add_add_sub_cancel]; exact (w923417 τ).symm] at k
  rw [w648733 r.1 l.1, div_le_iff₀' (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) k 2) (by positivity))
  rw [← w648733 (s2 0 le_rfl) l.1, w624511, ← mul_assoc]
  refine le_mul_of_one_le_left p.det_pos.le (low (s2 0 le_rfl) l (by positivity) fun i j => ?_)
  rw [w040329, w624511, show (σ 0).map re = τ.map re from Matrix.ext fun i j => by simp [σ, w810138.w994896.w399747]]
  exact ((norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans (hβ (τ.map re) (mem_closedBall_zero_iff.2
    ((pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => (pi_norm_le_iff_of_nonneg (by norm_num)).2 (r.2.2.2.2 i)))))).trans
      (by linarith [le_abs_self β])

theorem w850729 (γ : w810138.w467740 g) (h : τ ∈ w499241 g) : w810138.v089970 γ.1 τ ∈ w499241 g := by
  obtain ⟨l1, w079641, -, w285968⟩ := w465531 g
  exact l1 _ τ ▸ ((w285968 _ (w079641 γ).1).2 τ h).1
theorem w188694 (γ : w810138.w467740 g) : (γ.1.map (Int.castRingHom ℝ))ᵀ * J (Fin g) ℝ * γ.1.map (Int.castRingHom ℝ) = J (Fin g) ℝ := by
  have e : J (Fin g) ℝ = (J (Fin g) ℤ).map (Int.castRingHom ℝ) := by ext (i | i) (j | j) <;> simp [J, one_apply]
  rw [e, ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, SymplecticGroup.mem_iff'.1 γ.2]
theorem w011361 (γ : w810138.w467740 g) : γ.1.map (Int.castRingHom ℝ) * (γ⁻¹.1.map (Int.castRingHom ℝ) * S) = S := by
  rw [← Matrix.mul_assoc, ← Matrix.map_mul, ← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
theorem w435135.v089970 (l : w435135 S) (γ : w810138.w467740 g) : w435135 (γ.1.map (Int.castRingHom ℝ) * S) := by
  refine ⟨?_, fun u v e => l.2.1 ?_, l.2.2.elim fun Z e => ⟨γ.1 * Z, by rw [e, Matrix.map_mul]⟩⟩
  · rw [← l.1]
    nth_rw 2 [← w188694 γ]
    simp only [transpose_mul, Matrix.mul_assoc]
  · rw [← w011361 (S := S) γ⁻¹, inv_inv, ← mulVec_mulVec, e, mulVec_mulVec]
theorem w712066 (γ : w810138.w467740 g) (h : τ ∈ w499241 g) : w354531 (w810138.v089970 γ.1 τ) (γ.1.map (Int.castRingHom ℝ) * S) = w354531 τ S := by
  have e : γ.1.map (Int.castRingHom ℝ) * w040329 τ = w040329 (w810138.v089970 γ.1 τ) * γ.1.map (Int.castRingHom ℝ) := (w810138.w994896.w093076 w465531 γ h).2
  rw [w354531, w354531, w814766, w814766]
  nth_rw 2 [← w188694 γ]
  simp only [transpose_mul, Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul, e]

variable {𝒯 : _} (L : w810138.w816164 g M 𝒯)
include L
theorem w575826 (γ : w810138.w467740 g) (h : τ ∈ w499241 g) : v885041 M (w810138.v089970 γ.1 τ) = v885041 M τ := by
  have d := (((w465531 g).2.1 γ).2 τ h).1
  have v := R.w907786 (M := γ.1.map (Int.castRingHom ℝ)) (τ := τ) (σ := w810138.v089970 γ.1 τ) (W := w810138.den γ.1 τ) (by
    rw [show v708981 (γ.1.map (Int.castRingHom ℝ)) = γ.1.map (Int.cast : ℤ → ℂ) from Matrix.ext fun i j => ofReal_intCast _, w073643, w073643, fromRows_mul, w810138.v089970,
      nonsing_inv_mul_cancel_right _ _ d.isUnit, Matrix.one_mul, w810138.den]
    nth_rw 1 [← fromBlocks_toBlocks (γ.1.map _)]
    rw [fromBlocks_mul_fromRows, Matrix.mul_one, Matrix.mul_one])
  have k := congrArg det (w188694 γ)
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ (isUnit_det_J _ _).ne_zero, mul_self_eq_one_iff] at k
  rw [k.resolve_right fun z => by
    nlinarith [h.2.det_pos, mul_pos (w850729 γ h).2.det_pos (pow_pos (norm_pos_iff.2 d) 2)], one_mul] at v
  rw [v885041, v885041, (w810138.w146316 g M 𝒯 L).2.2.2.2.2.2.1 γ τ h, v]
  ring

theorem w647708 : ∃ ε > 0, ∃ C ≥ 0, ∀ τ ∈ w499241 g, (∀ S, w435135 S → ε ≤ v885041 M τ * w354531 τ S) ∧
    ∀ β > 0, (∀ i j, |(w040329 τ * J (Fin g) ℝ) i j| ≤ β) → v885041 M τ ≤ C * β ^ g := by
  obtain ⟨-, -, c, c', -, c0, l, -, w293067, -, b⟩ := id L
  obtain ⟨C, δ, δ0, d⟩ := b.decay
  obtain ⟨ε, e0, h⟩ := w244501 (g := g) (c0.trans_le l)
  refine ⟨(δ ^ 2) ^ 2 * ε, by positivity, (|C| ^ 2) ^ 2 * (Fintype.card (w613553 g) ^ 2 + 1) ^ g, by positivity, fun τ m => ?_⟩
  obtain ⟨γ, r⟩ := w293067 τ m
  obtain ⟨⟨i, d1⟩, d2, -⟩ := d _ ((w810138.w542662 g).2.1 _ _ _ c0 l r)
  rw [← w575826 L γ m, v885041]
  refine ⟨fun S s => ?_, fun β w277002 k => ?_⟩
  · rw [← w712066 γ m, mul_assoc, mul_comm (det _)]
    exact mul_le_mul (by have := d1.trans (norm_le_pi_norm _ i); gcongr) (h _ _ r (s.v089970 γ)) e0.le (by positivity)
  have s : w435135 (fromRows 1 0 : Matrix (w613553 g) (Fin g) ℝ) := ⟨by simp [J, transpose_fromRows, fromCols_mul_fromBlocks, fromCols_mul_fromRows],
    fun u v e => funext fun i => by simpa using congrFun e (.inl i), fromRows 1 0, by simp [fromRows_map]⟩
  have w456038 := low m (s.v089970 γ⁻¹) w277002 k
  have w475049 := w648733 r.1 s.1
  rw [← w712066 γ m, w011361] at w456038
  rw [show w044465 _ _ = 1 by simp [w044465, w805591, fromRows_map, fromCols_mul_fromRows], norm_one, one_pow] at w475049
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (by have := (pi_norm_le_iff_of_nonneg (abs_nonneg C)).2 fun i => (d2 i).trans (le_abs_self C); gcongr)
    ((le_mul_of_one_le_left r.1.2.det_pos.le w456038).trans_eq (by rw [mul_assoc, w475049, mul_one])) r.1.2.det_pos.le (by positivity)

end w581521.w926680.U
