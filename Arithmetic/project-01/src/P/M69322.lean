import P.M55095

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace w018216.v568754
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

namespace w300491
variable {K : Type} [Field K]

theorem w937067 (x : Option K) : w752720 x ≠ 0 := by
  cases x with
  | none => exact fun h => one_ne_zero (congrFun h 0)
  | some a => exact fun h => one_ne_zero (congrFun h 1)

theorem w115115 (x : Option K) : w231031 (w752720 x) = x := by cases x <;> simp [w231031, w752720]

theorem w194553 {c : K} (hc : c ≠ 0) (v : Fin 2 → K) : w231031 (c • v) = w231031 v := by
  simp [w231031, hc, mul_div_mul_left]

theorem w317189 {v : Fin 2 → K} (w573381 : v ≠ 0) : ∃ c : K, c ≠ 0 ∧ w752720 (w231031 v) = c • v := by
  by_cases h : v 1 = 0
  · have h0 : v 0 ≠ 0 := fun h0 => w573381 (funext fun i => by fin_cases i <;> simp [h, h0])
    exact ⟨(v 0)⁻¹, inv_ne_zero h0, funext fun i => by fin_cases i <;> simp [w231031, w752720, h, h0]⟩
  · exact ⟨(v 1)⁻¹, inv_ne_zero h, funext fun i => by fin_cases i <;> simp [w231031, w752720, h, div_eq_inv_mul]⟩

theorem v193183 (u : GL (Fin 2) K) (v : Fin 2 → K) : (u⁻¹).1.mulVec (u.1.mulVec v) = v := by
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]

theorem w469265 (u : GL (Fin 2) K) {v : Fin 2 → K} (w573381 : v ≠ 0) : u.1.mulVec v ≠ 0 := fun h =>
  w573381 (by rw [← v193183 u v, h, Matrix.mulVec_zero])

def v481252 (u : GL (Fin 2) K) (x : Option K) : Option K := w231031 (u.1.mulVec (w752720 x))

theorem w246961 (u : GL (Fin 2) K) {v : Fin 2 → K} (w573381 : v ≠ 0) : v481252 u (w231031 v) = w231031 (u.1.mulVec v) := by
  obtain ⟨c, hc, h⟩ := w317189 w573381
  rw [v481252, h, Matrix.mulVec_smul, w194553 hc]

theorem w333156 (u : GL (Fin 2) K) : Function.Injective (v481252 u) :=
  Function.LeftInverse.injective (g := v481252 u⁻¹) fun x => by
    rw [v481252.eq_1 u, w246961 _ (w469265 u (w937067 x)), v193183, w115115]

end w300491

theorem w493812 : w654583 → w882884 → w967217 := by
  intro w894543 w258653 de hde K _ _ f T
  obtain ⟨C, -, w894543⟩ := w894543 de hde
  have i0 : 0 ≤ ⨅ u : GL (Fin 2) K, w458449 de (w623709 u f.F f.G) := Real.iInf_nonneg fun _ => logHeight_nonneg _
  obtain ⟨u, hu⟩ := exists_lt_of_ciInf_lt (lt_add_one (⨅ u : GL (Fin 2) K, w458449 de (w623709 u f.F f.G)))
  obtain ⟨g, h₁, h₂, h₃⟩ := w258653 de hde K f u
  have d1 : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast finrank_pos
  refine ⟨le_add_of_nonneg_right i0, g, T.image (w300491.v481252 u), h₂, ?_, card_image_of_injective _ (w300491.w333156 u),
    fun x' hx' => ?_⟩
  · rw [h₁, h₂, size]; linarith
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 hx'
    refine ⟨x, hx, ?_⟩
    rw [w484841, w484841, w300491.v481252, (w894543 K g _ (w300491.w469265 u (w300491.w937067 x))).2.2.2.2.2,
      (h₃ _).2 (w300491.w937067 x)]

theorem v414535 : w459039 := by
  intro K L _ _ σ σ' a b c e X hX w713276 h
  obtain ⟨p, hp, q, hq, r, hr, w837989, pr, w343542⟩ := two_lt_card.1 hX
  have d : (!![q - r, -p * (q - r); q - p, -r * (q - p)] : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by
    rw [Matrix.det_fin_two_of, show (q - r) * (-r * (q - p)) - -p * (q - r) * (q - p) = (q - r) * (q - p) * (p - r) by
      ring]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.2 w343542) (sub_ne_zero.2 w837989.symm)) (sub_ne_zero.2 pr)
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ d, fun x hx t ht => ?_⟩
  have v0 : (Matrix.GeneralLinearGroup.mkOfDetNeZero _ d).1.mulVec ![x, 1] 0 = (x - p) * (q - r) := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have v1 : (Matrix.GeneralLinearGroup.mkOfDetNeZero _ d).1.mulVec ![x, 1] 1 = (x - r) * (q - p) := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  rw [w231031, v0, v1] at ht
  split_ifs at ht with h0
  obtain rfl := Option.some.inj ht
  have z : (!![σ x * σ' x, σ x, σ' x, 1; σ p * σ' p, σ p, σ' p, 1; σ q * σ' q, σ q, σ' q, 1; σ r * σ' r, σ r, σ' r, 1] :
      Matrix (Fin 4) (Fin 4) L).det = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨![a, b, c, e], fun h0 => w713276
      ⟨congrFun h0 0, congrFun h0 1, congrFun h0 2, congrFun h0 3⟩, funext fun i => ?_⟩
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    · linear_combination h x hx
    · linear_combination h p hp
    · linear_combination h q hq
    · linear_combination h r hr
  rw [map_div₀, map_div₀, div_eq_div_iff ((_root_.map_ne_zero σ).2 h0) ((_root_.map_ne_zero σ').2 h0)]
  simp only [map_mul, map_sub]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove] at z
  first | linear_combination z | linear_combination -z

theorem w207706 : w561542 → w081408 → w155643 → w967217 → ∀ de, w576900 de := by
  intro w844132 w270089 w896826 w493812 de hde w641148
  obtain ⟨C, hC, sup⟩ := w844132 de hde
  obtain ⟨c₀, ha⟩ := w270089 de C hde hC sup w641148
  have hb := w896826 de C hde hC sup
  set c₁ := c₀ + 1024 with hc₁
  obtain ⟨A, hA⟩ : ∃ A, A = (de * c₁) ^ 1080 := ⟨_, rfl⟩
  have w160042 : 0 < A := by rw [hA]; exact pow_pos (Nat.mul_pos (by omega) (by omega)) _
  refine ⟨2 * A, by omega, ?_⟩
  suffices h : ∀ (d : ℕ) (K : Type) [Field K] [NumberField K] (f : w247009 K de) (T : Finset (Option K)),
      finrank ℚ K = d → (∀ x ∈ T, w633609 f x ≤ size f / (2 * A * d ^ 1080 : ℕ)) → T.card ≤ 2 * A * d ^ 1080 by
    intro K _ _ f T hT
    exact_mod_cast h _ K f T rfl fun x hx => by simpa using hT x hx
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro K _ _ f₀ T₀ hd hT₀
  obtain ⟨hs, f, T, e₁, e₂, e₃, e₄⟩ := w493812 de hde K f₀ T₀
  have d0 : 0 < d := hd ▸ finrank_pos
  have hT : ∀ x ∈ T, w633609 f x ≤ size f / (2 * A * d ^ 1080 : ℕ) := fun x hx => by
    obtain ⟨y, hy, e⟩ := e₄ x hx
    rw [e, e₁]; exact hT₀ y hy
  have s0 : 0 ≤ size f := by rw [e₁]; exact (Nat.cast_nonneg _).trans hs
  rw [← e₃]
  obtain ⟨W, hW⟩ : ∃ W, W = de ^ (Nat.log de (c₁ * d) + 1) := ⟨_, rfl⟩
  have W₁ : c₁ * d ≤ W := by rw [hW]; exact (Nat.lt_pow_succ_log_self (by omega) _).le
  have W₂ : W ≤ de * c₁ * d := by
    rw [hW, pow_succ', mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (Nat.mul_pos (by omega) d0).ne')
  have w492572 : 0 < W := lt_of_lt_of_le (Nat.mul_pos (by omega) d0) W₁
  have W₃ : ∀ j ≤ 1080, W ^ j ≤ A * d ^ 1080 := fun j hj =>
    (Nat.pow_le_pow_right w492572 hj).trans (by rw [hA, ← mul_pow]; exact Nat.pow_le_pow_left W₂ _)
  have w942729 : ∀ x ∈ T, w633609 f x ≤ size f / W ^ 1000 := fun x hx => (hT x hx).trans (by
    refine div_le_div_of_nonneg_left s0 (pow_pos (Nat.cast_pos.2 w492572) _) ?_
    rw [← Nat.cast_pow, Nat.cast_le, mul_assoc]
    have := W₃ 1000 (by norm_num)
    omega)
  rw [mul_assoc]
  by_cases w456816 : ∀ σ σ' : K →+* w340002, σ ≠ σ' → ¬ w739545 σ σ' (W ^ 513) (2 * C * size f / finrank ℚ K / W ^ 5)
  · have a := ha K f T _ W hW (by rw [hd]; exact (Nat.mul_le_mul_right _ (by omega)).trans W₁) e₂ w942729 w456816
    have b := W₃ 1041 (by norm_num)
    omega
  push Not at w456816
  obtain ⟨σ, σ', hσ, w456816⟩ := w456816
  rcases hb K f T _ W σ σ' hW (by rw [hd]; exact (Nat.mul_le_mul_right _ (by omega)).trans W₁) e₂ w942729 hσ w456816 with
    a | ⟨K', _, _, f', T', k₁, k₂, k₃⟩
  · have b := W₃ 673 (by norm_num)
    omega
  have w947292 : 0 < finrank ℚ K' := finrank_pos
  have p : 2 * finrank ℚ K' ^ 1080 ≤ d ^ 1080 := by
    rw [pow_succ' _ 1079, pow_succ' d 1079, ← mul_assoc]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
  have p' : 2 * A * finrank ℚ K' ^ 1080 ≤ A * d ^ 1080 := by
    rw [mul_comm 2 A, mul_assoc]; exact Nat.mul_le_mul_left _ p
  have q := ih _ (by omega) K' f' T' rfl fun x hx => by
    refine (k₃ ((2 * A * d ^ 1080 : ℕ) : ℝ)⁻¹ (inv_nonneg.2 (Nat.cast_nonneg _))
      (fun x hx => by rw [← div_eq_inv_mul]; exact hT x hx) x hx).trans ?_
    rw [← div_eq_inv_mul]
    refine div_le_div_of_nonneg_left ((Nat.cast_nonneg _).trans (w493812 de hde K' f' ∅).1)
      (Nat.cast_pos.2 (Nat.mul_pos (by omega) (pow_pos w947292 _))) (Nat.cast_le.2 (p'.trans ?_))
    rw [mul_assoc]; omega
  have b := W₃ 672 (by norm_num)
  omega

end w018216.v568754
