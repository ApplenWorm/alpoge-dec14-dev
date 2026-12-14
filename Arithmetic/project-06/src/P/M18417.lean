import P.M20832

noncomputable section
namespace w439130.w906888.w735106
open MvPolynomial NumberField
open w439130.v896959 (w168457)
open w439130.E.w735106 (w147868 w455204 w927159 w885182 w029735 w232697 w529005 w582906 w110935)

private lemma w418167 (hH : w291650) {F : Type} [Field F] [NumberField F] {q : ℕ} (hq : q.Prime)
    {x : 𝓞 F} (hx : x ≠ 0) :
    (q : ℝ) ^ w986759 q x ≤ house (x : F) ∧ house (x : F) < (q : ℝ) ^ (w986759 q x + 1) := by
  have h1 : 1 ≤ house (x : F) := (hH F x x).1 hx
  have h0 : ⌊house (x : F)⌋₊ ≠ 0 := by
    have : 1 ≤ ⌊house (x : F)⌋₊ := Nat.le_floor (by simpa using h1)
    omega
  unfold w986759
  refine ⟨?_, ?_⟩
  · calc (q : ℝ) ^ Nat.log q ⌊house (x : F)⌋₊ = ((q ^ Nat.log q ⌊house (x : F)⌋₊ : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (⌊house (x : F)⌋₊ : ℝ) := by exact_mod_cast Nat.pow_log_le_self q h0
      _ ≤ house (x : F) := Nat.floor_le (by linarith)
  · calc house (x : F) < (⌊house (x : F)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      _ ≤ ((q ^ (Nat.log q ⌊house (x : F)⌋₊ + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self hq.one_lt _)
      _ = (q : ℝ) ^ (Nat.log q ⌊house (x : F)⌋₊ + 1) := by push_cast; rfl

private lemma w591748 (hH : w291650) {F : Type} [Field F] [NumberField F] {q : ℕ} (hq : 1 ≤ q) (i : ℕ) :
    w168457 ((q : 𝓞 F) ^ i) = i * Real.log q := by
  obtain ⟨w, hw⟩ := (hH F ((q : 𝓞 F) ^ i) 0).2.2.1
  have hc : (((q : 𝓞 F) ^ i : 𝓞 F) : F) = ((q ^ i : ℕ) : F) := by push_cast; rfl
  have hh : house (((q : 𝓞 F) ^ i : 𝓞 F) : F) = (q : ℝ) ^ i := by
    rw [hw, hc, InfinitePlace.map_natCast]; push_cast; rfl
  have h1 : (1 : ℝ) ≤ (q : ℝ) ^ i := one_le_pow₀ (by exact_mod_cast hq)
  rw [w168457, hh, max_eq_right h1, Real.log_pow]

private lemma w717753 {ι : Type} (w : ι → ℕ) (l : ι) : w110935 w (X l : MvPolynomial ι ℤ) = w l := by
  simp [w110935, MvPolynomial.support_X, Finsupp.weight_apply, Finsupp.sum_single_index]

theorem w709842 : w827347 := by
  intro hH F _ _ ι n s k hn hnk Q' J z u τ q c w513829 hq hη hQ hz hu j a ha
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hs : (0 : ℝ) < w885182 k := by simp only [w885182]; push_cast; linarith
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  obtain ⟨hlo, hhi⟩ := w418167 hH hq (hu j)
  have h1 : 1 ≤ house (z (u j) : F) := (hH F (z (u j)) (z (u j))).1 (hu j)
  have w938938 : w168457 (z (u j)) = Real.log (house (z (u j) : F)) := by rw [w168457, max_eq_right h1]
  have w250135 : (w986759 q (z (u j)) : ℝ) * Real.log q ≤ w168457 (z (u j)) := by
    rw [w938938, ← Real.log_pow]; exact Real.log_le_log (pow_pos (by exact_mod_cast hq.pos) _) hlo
  have hlt : w168457 (z (u j)) - w986759 q (z (u j)) * Real.log q < Real.log q := by
    rw [w938938]
    have h2 := Real.log_lt_log (by linarith) hhi
    rw [Real.log_pow] at h2; push_cast at h2; linarith
  obtain ⟨w147078, w551961, w682388⟩ := hz (u j)
  rcases ha with rfl | rfl
  · simp only [w859413, w716883, w232697, w696057, w147868, w699046, Matrix.cons_val_zero]
    refine ⟨?_, ?_⟩
    · have he : 1 / (4 * (w885182 k : ℝ)) * (w885182 k * J) = J / 4 := by field_simp
      rw [he]; nlinarith
    · calc (Q' : ℝ) * (w168457 (z (u j)) - w986759 q (z (u j)) * Real.log q) ≤ Q' * Real.log q :=
            mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg _)
        _ ≤ w885182 k * J := hQ
  · simp only [w859413, w716883, w232697, w696057, w147868, w699046, Matrix.cons_val_one, Matrix.cons_val_zero, w717753]
    have hR : (0 : ℝ) < w582906 n k := by simp only [w582906]; push_cast; positivity
    have w061138 : J / (w582906 n k * Real.log q) ≤ w529005 n k q J := Nat.le_ceil _
    have w629535 : (w529005 n k q J : ℝ) < J / (w582906 n k * Real.log q) + 1 := Nat.ceil_lt_add_one (by positivity)
    have w528198 : (w582906 n k : ℝ) * τ (u j) ≤ w927159 n k τ (u j) := Nat.le_ceil _
    have w157548 : J / (w582906 n k * Real.log q) * Real.log q = J / w582906 n k := by field_simp
    refine ⟨?_, ?_⟩
    · have key : (w927159 n k τ (u j) : ℝ) * w029735 n k * (w885182 k * J) =
          w927159 n k τ (u j) * (J / w582906 n k + w455204 k * J) := by
        unfold w029735; field_simp
      have hb : (w529005 n k q J : ℝ) * Real.log q ≤ J / w582906 n k + w455204 k * J := by
        have := mul_lt_mul_of_pos_right w629535 hlq
        rw [add_mul, w157548, one_mul] at this; linarith
      rw [key]; push_cast
      rw [mul_comm (w529005 n k q J : ℝ), mul_assoc]
      exact mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
    · rw [w591748 hH hq.one_lt.le]
      have w845335 : τ (u j) * J ≤ w927159 n k τ (u j) * (w529005 n k q J * Real.log q) := by
        have h3 : J / w582906 n k ≤ w529005 n k q J * Real.log q := by
          rw [← w157548]; exact mul_le_mul_of_nonneg_right w061138 hlq.le
        have h4 : τ (u j) * J = (w582906 n k * τ (u j)) * (J / w582906 n k) := by field_simp
        rw [h4]
        exact mul_le_mul w528198 h3 (by positivity) (Nat.cast_nonneg _)
      have hneg : (w986759 q (z (u j)) : ℝ) * Real.log q - ((w529005 n k q J * w927159 n k τ (u j) : ℕ) : ℝ) * Real.log q ≤ 0 := by
        push_cast; nlinarith
      calc (Q' : ℝ) * ((w986759 q (z (u j)) : ℝ) * Real.log q - ((w529005 n k q J * w927159 n k τ (u j) : ℕ) : ℝ) * Real.log q)
          ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hneg
        _ ≤ w885182 k * J := by positivity

end w439130.w906888.w735106
