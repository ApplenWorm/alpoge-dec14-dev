import P.M58304

set_option autoImplicit false
namespace w299695
open w810138
namespace w090616
variable {j R b : ℕ} {x y : ℝ}
theorem w156992 (h : x ≤ R) (h0 : 0 ≤ x) : w090616 j R x := v570375 h0 h
theorem v964276 (hx : w090616 j R x) (hy : w090616 j R y⁻¹) : w090616 (j + 1) R (x / y) := div_eq_mul_inv x y ▸ hx.mul hy
theorem v121055 (hx : w090616 j R x) (hy : w090616 j R y) : w090616 (j + 1) R (x - y) :=
  sub_eq_add_neg x y ▸ hx.add (hy.v558824 (abs_neg y).le)
theorem v135646 (hx : w090616 j R x⁻¹) (hy : w090616 j R y⁻¹) : w090616 (j + 1) R (x * y)⁻¹ := mul_inv x y ▸ hx.mul hy
theorem v045291 (hx : w090616 j R x⁻¹) (hb : Le j R b) : w090616 (j + 2) R (x ^ b)⁻¹ := _root_.inv_pow x b ▸ hx.pow hb
theorem v796567 (hy : w090616 j R y) (hx : w090616 j R x⁻¹) : w090616 (j + 1) R (x / y)⁻¹ := _root_.inv_div x y ▸ hy.v964276 hx
theorem v261820 (h : x ≤ R) : w090616 j R (Real.sqrt x) := v570375 (Real.sqrt_nonneg x)
  (Real.sqrt_le_iff.2 ⟨R.cast_nonneg, h.trans (by exact_mod_cast Nat.le_self_pow two_ne_zero R)⟩)
theorem v222264 (hx : w090616 j R x) (hy : w090616 j R x⁻¹) : w090616 (j + 1) R (Real.log x) := by
  refine (hx.v146156.add hy.v146156).v558824 (le_trans ?_ (le_abs_self _))
  have h1 := Real.log_le_self (abs_nonneg x)
  have h2 := Real.log_le_self (abs_nonneg x⁻¹)
  rw [Real.log_abs] at h1 h2
  rw [Real.log_inv] at h2
  exact abs_le.2 ⟨by linarith [abs_nonneg x], by linarith [abs_nonneg x⁻¹]⟩
end w090616
variable {g M R n : ℕ} {x y : ℝ}
theorem w813788 (hR : w524132 R) (h : w090616 99 R x) : x ≤ E 1 R := w117147 (k := 0) hR h
theorem w839805 {k : ℕ} (hR : w524132 R) (hx : x ≤ E k R) (h0 : 0 ≤ y) (h : w090616 98 (E k R) y) : x * y ≤ E (k + 1) R :=
  (mul_le_mul_of_nonneg_right hx h0).trans (w117147 hR ((w090616.v508012 (Le.v570375 le_rfl)).mul h))
theorem w626886 (hx : x⁻¹ ≤ R) (hy : y⁻¹ ≤ R) : (min x y)⁻¹ ≤ R := by
  rcases min_choice x y with h | h <;> rwa [h]
theorem w524132.v959750 (hR : w524132 R) : (1 : ℝ)⁻¹ ≤ R := by
  rw [_root_.inv_one]; exact_mod_cast le_trans (by norm_num) hR
theorem w651855 (h : x ≤ n) : x < 2 ^ n := h.trans_lt (by exact_mod_cast Nat.lt_two_pow_self)
theorem w955569 {ι : Type} [Fintype ι] (hR : w524132 R) (h : Fintype.card ι ≤ R) : Fintype.card (ι × ι) ≤ E 1 R :=
  w938564 hR (by rw [Fintype.card_prod]; repeat' first | exact w299695.Le.v570375 (by with_reducible assumption) | exact w299695.w090616.w156992 (by with_reducible assumption) (by positivity) | exact w299695.w090616.v261820 (by with_reducible assumption) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.w090616.v508012 | apply w299695.w090616.add | apply w299695.w090616.mul | apply w299695.w090616.pow | apply w299695.w090616.v964276 | apply w299695.w090616.v121055 | apply w299695.w090616.v146156 | apply w299695.w090616.v222264 | apply w299695.w090616.v135646 | apply w299695.w090616.v045291 | apply w299695.w090616.v796567) | exact w299695.Le.v952775 | exact w299695.w090616.v952775)
theorem w079476 (hR : w524132 R) (h : g ≤ R) : Fintype.card (w613553 g) ≤ E 1 R :=
  w938564 hR (by simp only [Fintype.card_sum, Fintype.card_fin]; repeat' first | exact w299695.Le.v570375 (by with_reducible assumption) | exact w299695.w090616.w156992 (by with_reducible assumption) (by positivity) | exact w299695.w090616.v261820 (by with_reducible assumption) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.w090616.v508012 | apply w299695.w090616.add | apply w299695.w090616.mul | apply w299695.w090616.pow | apply w299695.w090616.v964276 | apply w299695.w090616.v121055 | apply w299695.w090616.v146156 | apply w299695.w090616.v222264 | apply w299695.w090616.v135646 | apply w299695.w090616.v045291 | apply w299695.w090616.v796567) | exact w299695.Le.v952775 | exact w299695.w090616.v952775)
theorem w302924 (hR : w524132 R) (h : g ≤ R) : Fintype.card (w613553 g × w613553 g) ≤ E 1 R :=
  w938564 hR (by simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]; repeat' first | exact w299695.Le.v570375 (by with_reducible assumption) | exact w299695.w090616.w156992 (by with_reducible assumption) (by positivity) | exact w299695.w090616.v261820 (by with_reducible assumption) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.w090616.v508012 | apply w299695.w090616.add | apply w299695.w090616.mul | apply w299695.w090616.pow | apply w299695.w090616.v964276 | apply w299695.w090616.v121055 | apply w299695.w090616.v146156 | apply w299695.w090616.v222264 | apply w299695.w090616.v135646 | apply w299695.w090616.v045291 | apply w299695.w090616.v796567) | exact w299695.Le.v952775 | exact w299695.w090616.v952775)
theorem w053744 (hR : w524132 R) (h : g ≤ R) : Fintype.card (w613553 g × w613553 g ⊕ w613553 g × w613553 g) ≤ E 1 R :=
  w938564 hR (by simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]; repeat' first | exact w299695.Le.v570375 (by with_reducible assumption) | exact w299695.w090616.w156992 (by with_reducible assumption) (by positivity) | exact w299695.w090616.v261820 (by with_reducible assumption) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.w090616.v508012 | apply w299695.w090616.add | apply w299695.w090616.mul | apply w299695.w090616.pow | apply w299695.w090616.v964276 | apply w299695.w090616.v121055 | apply w299695.w090616.v146156 | apply w299695.w090616.v222264 | apply w299695.w090616.v135646 | apply w299695.w090616.v045291 | apply w299695.w090616.v796567) | exact w299695.Le.v952775 | exact w299695.w090616.v952775)
theorem w546623 {r a : ℕ} (hR : w524132 R) (h : Le 99 (w731930 (99 * r) R) a) : a ≤ w731930 (99 * (r + 1)) R := by
  rw [mul_add_one, add_comm, ← w506559]; exact h (hR.w731930 _)
theorem w313451 (h : n ≤ E 1 R) : w731930 n R ≤ E 2 R := (w249048 h R).trans (w566885 _ (w633640 1 R))
theorem w389216 (G : w767388 g M R) : w524132 R ∧ g ≤ R := by
  have h := G.low.trans G.le.1
  refine ⟨le_trans ?_ ((w249048 (show 2 ≤ 3 by norm_num) _).trans h), (Nat.le_add_right g 8).trans ((w765902 _ _).trans h)⟩
  exact (show 65536 = w731930 2 4 by norm_num [w731930]).trans_le (w566885 2 (by omega))
theorem w222199 (G : w767388 g M R) : ∃ c C δ : ℝ, c = 1 / N.v040221 g ∧ 0 < c ∧ c⁻¹ ≤ R ∧ Base g M c (w102747 g M) ∧
    (∀ τ ∈ w499241 g, ∃ γ : w467740 g, v354052 c (v089970 γ.1 τ)) ∧ 0 < C ∧ 0 < δ ∧ C ≤ R ∧ C⁻¹ ≤ R ∧ δ ≤ R ∧ δ⁻¹ ≤ R ∧
    ∀ τ : w300491 g, v354052 c τ → (∃ i, δ ≤ ‖w814753 M τ i‖) ∧ (∀ i, ‖w814753 M τ i‖ ≤ C) ∧
      ∀ T ∈ w102747 g M, ‖∏ i ∈ T, w814753 M τ i‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im)) := by
  have h1 : (1 : ℝ) ≤ R := inv_one (G := ℝ) ▸ (w389216 G).1.v959750
  have h2 := (inv_le_one_of_one_le₀ h1).trans h1
  have := N.w546157 g
  exact ⟨_, R, _, rfl, by positivity, by simpa using G.red.2.2, G.base,
    fun τ h => (G.red.1 τ h).imp fun _ => G.red.2.1 _, by positivity, by positivity, le_rfl, h2,
    by rwa [one_div], by simp, G.decay⟩

end w299695
