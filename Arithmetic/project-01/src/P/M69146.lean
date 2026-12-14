import P.M78776
import P.M73395
import P.M72772

namespace w595962

open w242173.K Matrix Complex w439130.w611278 w277889 Height Module

variable {g M : ℕ}

theorem w508525 {e : ℕ} (he : e ≠ 0) (hL : w054315 g e ≤ M) (h₄ : 4 ∣ M) :
    w055978 g M (w277345 g - 1 / e) fun d => w860485 g M e * d := by
  have hpos : 0 < w867733 g := by
    unfold w867733 w493923
    positivity
  have hlt : 512 * 4 ^ g * e * w188319 g * g ^ 2 * (g + 1).factorial < M := by
    unfold w054315 at hL
    omega
  have hM : M ≠ 0 := by omega
  obtain ⟨S, _, X, hA, decay, w865349, s, n, hX⟩ := w472120 (g := g) (M := M)
    ((Nat.le_add_right _ _).trans hL) (even_iff_two_dvd.2 (Dvd.dvd.trans (by norm_num) h₄))
  rintro Ω w976298 L L' _ _ _ _ _ i y w ⟨κ, hy⟩ ⟨κ', hw⟩
  obtain ⟨χ, hχ, ne⟩ := w501563 w814561 w359012 hM h₄ w976298
  obtain ⟨ξ, hξ, h₀, h₁, h₂⟩ := hX Ω w976298
  have hD : 0 < w277345 g := by
    unfold w277345
    omega
  have hle : 4 ^ g ≤ 4 * w277345 g * (4 ^ g * e) :=
    (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero he)).trans (Nat.le_mul_of_pos_left _ (by omega))
  have card : Fintype.card (w529675 (Fin g) 2) + (4 * w277345 g * (4 ^ g * e) - 4 ^ g) =
      4 * w277345 g * (4 ^ g * e) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow, Nat.reduceMul]
    omega
  have w919816 : ((4 ^ g * e : ℕ) : ℝ) * (16 * Real.pi * w188319 g * g ^ 2 / M ^ 2) <
      Real.pi / (32 * (g + 1).factorial) := by
    have a : ((512 * 4 ^ g * e * w188319 g * g ^ 2 * (g + 1).factorial : ℕ) : ℝ) < (M : ℝ) ^ 2 := by
      exact_mod_cast hlt.trans_le (Nat.le_self_pow two_ne_zero M)
    have b := mul_lt_mul_of_pos_left a Real.pi_pos
    rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
    push_cast at b ⊢
    linarith
  have h := X.w019347 hA (decay χ hχ) w865349 w919816 card L' i _ 1 (w ^ 4) s ξ hξ κ 1 (n * κ' ^ 4) (h₀.trans hy)
    (h₁.trans (funext fun _ => by simp)) (h₂.trans (funext fun f => by simp [hw, mul_pow, mul_assoc])) fun c => by
      rw [h₀, w360781 w976298.1]
      exact mul_ne_zero (Complex.exp_ne_zero _) (ne c)
  have m : (0 : ℝ) < finrank L L' := Nat.cast_pos.2 finrank_pos
  have d : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
  have f : (finrank ℚ L' : ℝ) = finrank ℚ L * finrank L L' := by rw [← finrank_mul_finrank ℚ L L', Nat.cast_mul]
  have k : logHeight (algebraMap L L' ∘ y) = finrank L L' * logHeight y := by
    have := w823596.w384056.w276655 (algebraMap L L') y
    rw [f, div_eq_div_iff (by positivity) d.ne'] at this
    exact mul_right_cancel₀ d.ne' (this.trans (by ring))
  rw [logHeight_pow, k, f, Nat.cast_sub hle] at h
  beta_reduce
  rw [w274347, div_add' _ _ _ m.ne', le_div_iff₀ m, w860485]
  generalize w023460 (w421983 (w683768 g M) (4 * w277345 g) 0 (4 ^ g * e)) = c at h ⊢
  push_cast at h
  have e₁ : (1 : ℝ) ≤ e := Nat.one_le_cast.2 (Nat.pos_of_ne_zero he)
  have e₂ : (1 : ℝ) ≤ 4 ^ g := one_le_pow₀ (by norm_num)
  generalize (4 : ℝ) ^ g = E at h e₂
  have p := mul_nonneg (zero_le_one.trans e₂) (mul_nonneg m.le (logHeight_nonneg y))
  have q : (1 : ℝ) ≤ 4 * (E * e) := by nlinarith
  have r := le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg (α := ℝ) c) (mul_pos d m).le) q
  have u : (e : ℝ) * (1 / e) = 1 := mul_one_div_cancel (by positivity)
  refine le_of_mul_le_mul_left ?_ (one_pos.trans_le q)
  have v : 4 * (E * e) * ((w277345 g - 1 / e) * logHeight y * finrank L L') =
      (4 * w277345 g * (E * e) - 4 * E * (e * (1 / e))) * (finrank L L' * logHeight y) := by ring
  rw [v, u]
  linarith

private theorem w858350 : Computable w188319 := by
  unfold w188319
  fun_prop

theorem w469738 : Computable₂ w054315 := by
  have h : ∀ g e R : ℕ × ℕ → ℕ, Computable g → Computable e → Computable R → (∀ p, w188319 (g p) = R p) →
      Computable fun p => w054315 (g p) (e p) := fun g e R _ _ _ hR => by
    simp only [w054315, w867733, w493923, hR]
    repeat' with_reducible first
      | assumption | exact w823596.w686899.const _ | apply w823596.w686899.add | apply w823596.w686899.mul | apply w823596.w686899.pow | apply w823596.w686899.v038148
  exact h _ _ _ .fst .snd (w858350.comp .fst) fun _ => rfl

theorem w993099 : Computable fun x : ℕ × ℕ × ℕ => w860485 x.1 x.2.1 x.2.2 := by
  have h₁ : ∀ g M R : ℕ × ℕ × ℕ → ℕ, Computable g → Computable M → Computable R → (∀ p, w188319 (g p) = R p) →
      Computable fun p => w683768 (g p) (M p) := fun g M R _ _ _ hR => by
    simp only [w683768, hR]
    repeat' with_reducible first
      | assumption | exact w823596.w686899.const _ | apply w823596.w686899.add | apply w823596.w686899.mul | apply w823596.w686899.pow | apply w823596.w686899.v038148
  have h₂ : ∀ A k g e : ℕ × ℕ × ℕ → ℕ, Computable A → Computable k → Computable g → Computable e →
      Computable fun p => w421983 (A p) (4 * k p) 0 (4 ^ g p * e p) := fun A k g e _ _ _ _ => by
    unfold w421983
    repeat' with_reducible first
      | assumption | exact w823596.w686899.const _ | apply w823596.w686899.add | apply w823596.w686899.mul | apply w823596.w686899.pow
  have h₃ : Computable w277345 := by
    unfold w277345
    fun_prop
  have h₄ := h₂ _ _ _ _
    (h₁ _ _ _ .fst (Computable.fst.comp .snd) (w858350.comp .fst) fun _ => rfl) (h₃.comp .fst) .fst
    (Computable.snd.comp .snd)
  exact (w993052.comp h₄).of_eq fun _ => rfl

end w595962
