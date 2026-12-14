import P.M14940
import P.M83851

open w403962.w732699
namespace w595962

open Matrix Complex w439130.w611278 w277889 Height Module

theorem w703340 {g N : ℕ} (hN : 2 * w493923 g ≤ N) (h₄ : 4 ∣ N) :
    w545929 g N (w149822 g N) := by
  have hM : N ≠ 0 := (lt_of_lt_of_le (by unfold w493923; positivity) hN).ne'
  obtain ⟨S, _, X, r, t, hA, hr, decay, w865349, s, n, hX⟩ :=
    w890027 hN (even_iff_two_dvd.2 (Dvd.dvd.trans (by norm_num) h₄))
  rintro L _ _ i Ω a y x w h ⟨α, -, hy⟩ ⟨β, -, hx⟩ ⟨γ, -, hw⟩
  obtain ⟨χ, hχ, ne⟩ := w501563 w814561 w359012 hM h₄ h
  obtain ⟨ξ, hξ, e₁, e₂, e₃⟩ := hX (Ω, w635763 Ω a) h
  obtain ⟨d, -, d₁, d₂⟩ := w538370 (N := N) h a
  obtain ⟨K, _, _, f, j, η, hf, hη, w573381⟩ :=
    w832892 i (n := 2 * N ^ 2) (by positivity) (w864774 (g := g) (M := N))
  have card : Fintype.card (v892385 (Fin g) 2) + 7 * 4 ^ g = 8 * 4 ^ g := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow, Nat.reduceMul]
    omega
  have k := X.w019347 hA (decay χ hχ) w865349 (by
    exact_mod_cast hr) card K j (fun b => η b * f (y b)) (fun b => η b * f (x b))
    ((fun I => (∏ o, η (I o)) * f (w I)) ^ 4) s ξ hξ α (d * β) (n * (d ^ (g + 1) * γ) ^ 4)
    (e₁.trans (funext fun b => by
      have e : w498431 Ω (w680086 b) = α * i (y b) := congrFun hy b
      simp only [w360781 h.1, e, Pi.smul_apply, Function.comp_apply, map_mul,
        hη, hf,
        smul_eq_mul]
      ring))
    (e₂.trans (funext fun b => by
      simp only [d₁, hx, Pi.smul_apply, Function.comp_apply, map_mul, hη, hf, smul_eq_mul]
      ring))
    (e₃.trans (funext fun I => by
      simp only [d₂, hw, Pi.smul_apply, Pi.pow_apply, Function.comp_apply, map_pow, map_mul,
        map_prod, hη, hf,
        smul_eq_mul]
      ring))
    fun o => by
      rw [e₁, w360781 h.1]
      exact mul_ne_zero (w232323 _) (ne o)
  rw [logHeight_pow, w476748 f w573381, w476748 f w573381,
    w476748 f fun v I => by rw [map_prod, Finset.prod_eq_one fun o _ => w573381 v _]] at k
  have h1 : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
  have h2 : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.2 finrank_pos
  unfold w149822
  generalize w023460 (w421983 (w563413 g N) 8 (4 * (g + 1)) (4 ^ g)) = c at *
  have h4 : (1 : ℝ) ≤ 4 ^ g := one_le_pow₀ (by norm_num)
  have h5 : 0 ≤ logHeight y / finrank ℚ L := div_nonneg (logHeight_nonneg y) h1.le
  have w911673 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  rw [← div_le_div_iff_of_pos_right h1, add_div, add_div, mul_div_cancel_right₀ _ h1.ne',
    mul_div_assoc]
  push_cast at k
  generalize logHeight y / finrank ℚ L = Y at *
  generalize logHeight x / finrank ℚ L = Z at *
  generalize logHeight w / finrank ℚ L = W at *
  generalize (4 : ℝ) ^ g = E at *
  have h7 : 7 * E * Y + 4 * (g + 1) * E * Z ≤ 4 * E * W + c :=
    le_of_mul_le_mul_right (by linarith) h2
  refine le_of_mul_le_mul_left ?_ (show 0 < 4 * E by linarith)
  nlinarith [mul_nonneg h5 (zero_le_one.trans h4), mul_le_mul_of_nonneg_right h4 w911673]

end w595962
