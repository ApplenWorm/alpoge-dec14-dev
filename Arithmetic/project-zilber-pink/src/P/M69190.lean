import P.M92786
set_option autoImplicit false

noncomputable section
namespace w228282.w954241
open Matrix Complex Filter Topology w810138 w810138.w994896 w810138.w527224
open Real (posLog)
variable {g M : ℕ}

section
variable {k : Type} [Field k] {v : AbsoluteValue k ℝ} {E : ℝ} {n m : ℕ} {a b : k}
def w732326 (v : AbsoluteValue k ℝ) (E : ℝ) (n : ℕ) (a : k) : Prop := v a ≤ E ^ n
theorem w732326.mul (ha : w732326 v E n a) (hb : w732326 v E m b) : w732326 v E (n + m) (a * b) := by
  rw [w732326, map_mul, pow_add]; exact mul_le_mul ha hb (v.nonneg _) ((v.nonneg _).trans ha)
theorem w732326.pow (ha : w732326 v E m a) (n : ℕ) : w732326 v E (m * n) (a ^ n) := by
  rw [w732326, map_pow, pow_mul]; exact pow_le_pow_left₀ (v.nonneg _) ha n
theorem w732326.v480196 (ha : w732326 v E n a) : w732326 v E n (-a) := (v.map_neg a).trans_le ha
variable (h1 : 1 ≤ E) (hE : ∀ p q, v (p + q) ≤ E * max (v p) (v q))
include h1
theorem w732326.mono (ha : w732326 v E n a) (h : n ≤ m) : w732326 v E m a := le_trans ha (pow_le_pow_right₀ h1 h)
theorem w732326.v665726 : w732326 v E n 0 := v.map_zero.trans_le (by positivity)
include hE
theorem w732326.add (ha : w732326 v E n a) (hb : w732326 v E n b) : w732326 v E (n + 1) (a + b) :=
  (hE a b).trans (by rw [pow_succ']; exact mul_le_mul_of_nonneg_left (max_le ha hb) (zero_le_one.trans h1))
theorem w732326.v078602 {ι : Type} {f : ι → k} (h : ∀ i, w732326 v E n (f i)) (s : Finset ι) : w732326 v E (n + s.card) (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact .v665726 h1
  | cons i s _ ih => rw [Finset.sum_cons, Finset.card_cons]; exact w732326.add h1 hE (w732326.mono h1 (h i) le_self_add) ih
theorem w732326.v957874 {H κ : Type} [Fintype H] [DecidableEq κ] {w : H → k} {y : κ → k} (hw : ∀ η, w732326 v E 0 (w η))
    (hy : ∀ e, w732326 v E 0 (y e)) (i j : H → κ) (c : κ) : w732326 v E (1 + Fintype.card H) (v957874 w i j y c) :=
  have t : ∀ (p : Prop) [Decidable p] e, w732326 v E 0 (if p then y e else 0) := fun p _ e => by
    split_ifs; exacts [hy e, .v665726 h1]
  w732326.v078602 h1 hE (fun η => (hw η).mul (w732326.add h1 hE (t _ _) (t _ _))) _
end

theorem w177334 (h4 : 4 ∣ M) (h : 0 < M) : ∃ n : ℕ, ∀ τ ∈ w499241 g, ∀ (k : Type) [Field k] (φ : k →+* ℂ) (c₀ c₁ : w529675 g M) z
    (u x : w529675 g M → k) (v : AbsoluteValue k ℝ) (κ : ℝ) (ζ : k), φ ζ = ex (1 / (8 * M ^ 2)) → w814753 M τ c₀ ≠ 0 → w150603 M τ c₁ z ≠ 0 →
    (∀ c, φ (u c) = v455516 M c₀ τ c ∧ φ (x c) = w150603 M τ c z / w150603 M τ c₁ z ∧ v (x c) ≤ 1) → 0 ≤ κ →
    (∀ p q, v (p + q) ≤ Real.exp κ * max (v p) (v q)) → ∃ A : Matrix (w529675 g M) (w529675 g M) k,
      (∀ b c, v (A b c) ≤ Real.exp (n * (κ + posLog (v 2⁻¹) + ∑ e, (posLog (v (u e)) + posLog (v (u e)⁻¹))))) ∧
      ∀ w b, w926911 M τ c₀ 0 w b = ∑ c, φ (A b c) * w926911 M τ c₁ z w c := by
  refine ⟨g + g + 7 + 2 * Fintype.card (w613553 g → Fin 2), fun τ hτ k _ φ c₀ c₁ z u x v κ ζ hζ z0 w617143 hx w269957 hκ => ?_⟩
  choose hu hx w279451 using hx
  rw [Real.exp_nat_mul]
  obtain ⟨E, hE⟩ : ∃ E, Real.exp (κ + posLog (v 2⁻¹) + ∑ e, (posLog (v (u e)) + posLog (v (u e)⁻¹))) = E := ⟨_, rfl⟩
  have p0 := @Real.posLog_nonneg
  have s0 := fun e => Finset.single_le_sum (f := fun e => posLog (v (u e)) + posLog (v (u e)⁻¹))
    (fun e _ => add_nonneg p0 p0) (Finset.mem_univ e)
  generalize ∑ e, (posLog (v (u e)) + posLog (v (u e)⁻¹)) = S at s0 hE ⊢
  have s1 := (add_nonneg p0 p0).trans (s0 c₀)
  have w809962 : ∀ a, posLog (v a) ≤ κ + posLog (v 2⁻¹) + S → w732326 v E 1 a := fun a b => ((Real.le_exp_log _).trans
    (Real.exp_le_exp.2 ((le_max_right _ _).trans b))).trans (hE.trans (pow_one E).symm).le
  have h1 : 1 ≤ E := hE ▸ Real.one_le_exp (add_nonneg (add_nonneg w269957 p0) s1)
  have hA : ∀ p q, v (p + q) ≤ E * max (v p) (v q) := fun p q => (hκ p q).trans (mul_le_mul_of_nonneg_right
    (hE ▸ Real.exp_le_exp.2 (by linarith [@p0 (v 2⁻¹)])) ((v.nonneg _).trans (le_max_left _ _)))
  have w583709 := w809962 2⁻¹ (by linarith)
  have bu := fun e => w809962 (u e) (by linarith [s0 e, @p0 (v 2⁻¹), @p0 (v (u e)⁻¹)])
  have bi := fun e => w809962 (u e)⁻¹ (by linarith [s0 e, @p0 (v 2⁻¹), @p0 (v (u e))])
  replace w279451 : ∀ c, w732326 v E 0 (x c) := fun c => (w279451 c).trans (pow_zero E).ge
  have w229605 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  have w007793 : ∀ n : ℕ, w732326 v E 0 (ζ ^ n) := fun n => by
    rw [w732326, map_pow, (pow_eq_one_iff_of_nonneg (v.nonneg ζ) (n := 8 * M ^ 2) (by positivity)).1 (by
      rw [← map_pow, φ.injective (a₁ := ζ ^ _) (a₂ := 1) (by
        rw [map_pow, hζ, w571579, map_one]; exact (congrArg ex (by push_cast; field_simp)).trans (w158689 1)), map_one]),
      one_pow, pow_zero]
  rw [hE]
  choose q w087246 w105579 using fun a b => v500975 h4 h hτ (w175595 a + w175595 b + w175595 c₀)
  choose n p H using fun a b => w502888 h4 h a b (q a b) c₀ (w105579 a b)
  replace H := fun a b t => (Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _).trans
    (H a b τ hτ t z (w150603 M τ c₁ t) (w150603 M τ c₁ z))
  obtain ⟨y, hy⟩ : ∃ y : w529675 g M → k, ∀ a, φ (y a) = 2 ^ g * w150603 M τ a (z + z) * w814753 M τ c₀ ^ 3 / w150603 M τ c₁ z ^ 4 :=
    ⟨fun a => (u (q a c₀))⁻¹ * ∑ η, ζ ^ n a c₀ η * (x (p a c₀ η 2) * x (p a c₀ η 3)) * (x (p a c₀ η 0) * x (p a c₀ η 1)),
      fun a => by
        have := w087246 a c₀
        simp only [map_mul, map_inv₀, map_sum, map_pow, hu, hx, hζ, H, sub_self, w769913, v455516]
        field_simp⟩
  obtain ⟨n', p', D⟩ := w489787 (.trans ⟨2, rfl⟩ h4) h (a := w175595 c₁) (b := w175595 c₁) (c := w175595 c₁) (d := -w175595 c₁) (s := w175595 c₁)
    (add_neg_cancel_right _ _)
  replace D := D τ hτ z z z (-z) (-z) (by ring)
  simp only [w986420, add_neg_cancel, neg_zero, w769913, ← neg_add, neg_neg] at D
  replace D : ∑ η, 2⁻¹ ^ (g + g) * ζ ^ n' η * u (p' η 0) * u (p' η 2) * u (p' η 3) * y (p' η 1) = 1 := φ.injective (by
    rw [map_one, ← div_self (mul_ne_zero (pow_ne_zero g two_ne_zero) (mul_ne_zero (mul_ne_zero (mul_ne_zero w617143 w617143) w617143) w617143)),
      map_sum, eq_comm, div_eq_iff (by simpa using w617143), Finset.sum_mul]
    refine D.trans (Finset.sum_congr rfl fun η _ => ?_)
    simp only [map_mul, map_inv₀, map_pow, map_ofNat, hu, hy, hζ, v455516, inv_pow, pow_add]
    field_simp)
  have : Nonempty (w529675 g M) := ⟨c₀⟩
  obtain ⟨a, ha⟩ := Finite.exists_max fun a => v (y a)
  have w253539 : y a ≠ 0 := fun e => by
    simp [fun b => v.nonpos_iff.1 ((ha b).trans (congrArg v e).le |>.trans v.map_zero.le)] at D
  have bi' : w732326 v E (1 * (g + g) + 3 + Fintype.card (w613553 g → Fin 2)) (y a)⁻¹ := by
    rw [← one_div, ← D, Finset.sum_div]
    simp only [mul_div_assoc]
    exact w732326.v078602 h1 hA (fun η => (((((w583709.pow _).mul (w007793 _)).mul (bu _)).mul (bu _)).mul (bu _)).mul (m := 0)
      ((map_div₀ v _ _).trans_le ((div_le_one_of_le₀ (ha _) (v.nonneg _)).trans (pow_zero E).ge))) _
  let L : w529675 g M → w529675 g M → k := fun b =>
    v957874 (fun η => ζ ^ n a b η * (x (p a b η 2) * x (p a b η 3))) (p a b · 0) (p a b · 1) x
  have bL : ∀ b c, w732326 v E (1 + Fintype.card (w613553 g → Fin 2)) (L b c) := fun b => w732326.v957874 h1 hA (fun η => (w007793 _).mul ((w279451 _).mul (w279451 _))) w279451 _ _
  refine ⟨of fun b c => (y a)⁻¹ * ((u (q a b))⁻¹ * L b c + -((u (q a c₀))⁻¹ * u b * L c₀ c)), fun b c =>
    w732326.mono h1 (bi'.mul (w732326.add h1 hA (w732326.mono h1 ((bi _).mul (bL b c)) (by omega)) (((bi _).mul (bu b)).mul (bL c₀ c)).v480196))
      (by omega), fun w b => ?_⟩
  have w209388 := (w769913 τ c₀).trans_ne z0
  have := v629579 (κ := v455516 M c₀ τ (q a b)) (κ' := v455516 M c₀ τ (q a c₀)) (w963939 hτ w w209388 b)
    (w358962 _ (p a b · 0) (p a b · 1) (w963939 hτ w w617143)) (w358962 _ (p a c₀ · 0) (p a c₀ · 1) (w963939 hτ w w617143)) (by
      filter_upwards [w584159 hτ w w617143, w584159 hτ w w209388] with s c d
      rw [H a b, H a c₀, add_sub_cancel_left, zero_add, v455516, v455516]
      rw [zero_add] at d
      field_simp)
  rw [H a c₀] at this
  simp only [zero_smul, add_zero, sub_self, w769913, v455516] at this
  have w223984 := (map_ne_zero φ).2 w253539
  have e : 2 ^ g * (w150603 M τ a (z + z) * w814753 M τ c₀ * w814753 M τ (q a c₀) * w814753 M τ c₀) / (w150603 M τ c₁ z ^ 2 * w150603 M τ c₁ z ^ 2) =
      φ (y a) * (w814753 M τ (q a c₀) / w814753 M τ c₀) := by rw [hy]; field_simp
  rw [e] at this
  simp only [L, of_apply, map_mul, map_add, map_neg, map_inv₀, w049934, map_pow, hu, hx, hζ, mul_assoc, add_mul, neg_mul,
    ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_neg_distrib, v455516]
  rw [← (inv_mul_eq_iff_eq_mul₀ (div_ne_zero (w087246 a c₀) z0)).2 this]
  have := w087246 a b
  have := w087246 a c₀
  field_simp
  ring

end w228282.w954241
