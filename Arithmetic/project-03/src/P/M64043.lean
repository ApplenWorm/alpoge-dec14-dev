import P.M27526
import P.M65050

namespace w595962

open w242173.K Matrix Complex w439130.w611278

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : w312489 g}

private theorem w981632 (hM : M ≠ 0) (f : V (Fin g) → V (Fin g))
    (h₁ : ∀ b : w529675 (Fin g) M, v154270 M (f (v749107 b)) 0)
    (h₂ : ∀ b : w529675 (Fin g) M, ∃ b' : w529675 (Fin g) M, v154270 1 (f (v749107 b')) (v749107 b)) :
    ∃ (σ : w529675 (Fin g) M → w529675 (Fin g) M) (η : w529675 (Fin g) M → ℂ), Function.Surjective σ ∧
      (∀ b, η b ^ (4 * M ^ 2) = 1) ∧ (∀ b, v154270 1 (f (v749107 b)) (v749107 (σ b))) ∧ ∀ e Ω z b,
        w855666 b • w393588 e Ω z (f (v749107 b)) = η b • w855666 (σ b) • w393588 e Ω z (v749107 (σ b)) := by
  have h₃ (b : w529675 (Fin g) M) : ∃ (b' : w529675 (Fin g) M) (l : _), f (v749107 b) = v749107 b' + w502884 l := by
    obtain ⟨b', l, e⟩ := (h₁ b).w828406 hM
    exact ⟨b', l, by simpa [v422919, sub_eq_iff_eq_add'] using e⟩
  choose σ l hσ using h₃
  have h₄ (b) : v154270 1 (f (v749107 b)) (v749107 (σ b)) := ⟨l b, by simp [hσ, v422919]⟩
  refine ⟨σ, fun b => w855666 b * ex (((l b).1 ⬝ᵥ (l b).2 : ℤ) + sym (v749107 (σ b)) (w502884 (l b))) / w855666 (σ b),
    fun b => (h₂ b).imp fun b' e => w811532 ((h₄ b').symm.trans e), fun b => ?_, h₄, fun e Ω z b => ?_⟩
  · have k (b : w529675 (Fin g) M) : w855666 b ^ (4 * M ^ 2) = 1 := by
      rw [show 4 * M ^ 2 = 2 * M ^ 2 * 2 by ring, pow_mul, w864774, one_pow]
    rw [div_pow, mul_pow, k, k, show 4 * M ^ 2 = 2 * M * (2 * M) by ring, pow_mul, w910223 hM]
    simp
  · rw [hσ, w457311, smul_smul, smul_smul, div_mul_cancel₀ _ (show w855666 (σ b) ≠ 0 from w561525.w714227 _)]

theorem v818345.w660104 (T : v818345 (Fin g)) (hM : M ≠ 0) (h₂ : Even M) :
    ∃ s : w432204 g M, ∀ Ω W κ a, w421579 Ω → w421579 W → T.w643928 Ω W κ →
      s.w891620 (Ω, w443008 Ω a) (W, w443008 W (T.map a)) := by
  obtain ⟨γ, hγ, hφ⟩ := T.w849549
  obtain ⟨σ, η, hσ, hη, hc, w908846⟩ := w981632 hM γ.map (fun b => ((γ.w819990 M _ _).2
    (w397813 hM dvd_rfl b)).trans (γ.map_zero.w955924 h₂ hM))
    fun b => γ.w936063 hM h₂ (w397813 hM dvd_rfl b)
  have k (b : w529675 (Fin g) M) : (γ.phase (v749107 b) * η b) ^ (4 * M ^ 2) = 1 := by
    rw [mul_pow, hη, show 4 * M ^ 2 = 4 * M * M by ring, pow_mul, w561525.w971033, ← v422919, γ.w033751 M _ h₂, one_pow,
      one_mul]
  refine ⟨⟨σ, σ, Sum.elim (fun b => γ.phase (v749107 b) * η b) fun b => γ.phase (v749107 b) * η b, hσ, hσ,
    fun r => by cases r <;> exact k _, fun χ hχ q hq => ?_⟩, fun Ω W κ a w976298 hW h => ?_⟩
  · obtain ⟨q, rfl⟩ := γ.map.surjective q
    obtain ⟨c, hc'⟩ := hχ q ((γ.w819990 4 _ _).1 (hq.trans (γ.map_zero.w955924 (by decide) four_ne_zero).symm))
    exact ⟨c, ((hc _).symm.v873494 two_ne_zero (one_dvd 2)).trans ((γ.w819990 2 _ _).2 hc')⟩
  obtain ⟨d₁, B₁, d₁₀, t₁, e₁⟩ := w402069 w976298 0 a
  obtain ⟨B₂, t₂, e₂⟩ := h.w417150 w976298 hW
  obtain ⟨d₃, B₃, w663637, t₃, e₃⟩ := w402069 hW (w443008 W (T.map a)) (-T.map a)
  have z₃ : w443008 W (T.map a) + w443008 W (-T.map a) = 0 := by
    rw [← neg_one_smul ℝ (T.map a), w371225]
    simp
  rw [zero_add] at e₁
  rw [z₃] at e₃
  refine ⟨κ, d₁ * κ * d₃, h.1, mul_ne_zero (mul_ne_zero d₁₀ h.1) w663637, B₃ * B₂ * B₁, by simpa using (t₃.mul t₂).mul t₁,
    fun r => ?_⟩
  rcases r with b | b
  · change _ = κ • ((γ.phase (v749107 b) * η b) • w899672 M _ (.inl (σ b))) ᵥ* _
    rw [w071254 w976298, w071254 hW, mul_smul, ← w908846, (e₁ _).1, e₂, (e₃ _).1, hφ, hγ]
    simp only [smul_vecMul, vecMul_vecMul, smul_smul, Matrix.mul_assoc]
    congr 1
    ring
  · change _ = (d₁ * κ * d₃) • ((γ.phase (v749107 b) * η b) • w899672 M _ (.inr (σ b))) ᵥ* _
    rw [w177509 w976298, w177509 hW, mul_smul (γ.phase _), ← w908846, (e₁ _).2, e₂, (e₃ _).2, hφ, hγ, map_add,
      add_assoc, neg_add_cancel_left]
    simp only [smul_vecMul, vecMul_vecMul, smul_smul, Matrix.mul_assoc]
    congr 1
    have e : ex (sym (v749107 b) a) * ex (sym (v422919 2 T.w755921) (T.map a + T.map (v749107 b))) *
        ex (sym (T.map a + (T.map (v749107 b) + v422919 2 T.w755921)) (-T.map a)) =
        ex (sym (v422919 2 T.w755921) (T.map (v749107 b))) := by
      rw [← w561525.w958366, ← w561525.w958366, ← ofReal_add, ← ofReal_add, ← T.sym_map (v749107 b)]
      congr 2
      simp only [sym, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, add_dotProduct, dotProduct_add,
        dotProduct_neg, dotProduct_comm (T.map a).2]
      ring
    linear_combination w855666 b * d₁ * κ * d₃ * e

theorem w428862 (hM : M ≠ 0) (l : (Fin g → ℤ) × (Fin g → ℤ)) : ∃ s : w432204 g M,
    ∀ Ω z, w421579 Ω → s.w891620 (Ω, z + w443008 Ω (v422919 M l)) (Ω, z) := by
  have h₀ : v154270 M (v422919 M l) 0 := ⟨l, sub_zero _⟩
  obtain ⟨σ, η, hσ, hη, -, w908846⟩ := w981632 hM (v422919 M l + ·) (fun b => (w642523 _ b).trans h₀)
    fun b => (((w397813 hM dvd_rfl b).trans h₀.symm).w828406 hM).imp fun _ => v154270.symm
  refine ⟨⟨id, σ, Sum.elim (fun _ => 1) fun b => ex (sym (v749107 b) (v422919 M l)) * η b, Function.surjective_id, hσ,
    fun r => ?_, fun _ h => h⟩, fun Ω z w976298 => ?_⟩
  · rcases r with b | b
    · exact one_pow _
    have M0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
    rw [Sum.elim_inr, mul_pow, hη, mul_one, w561525.w971033, v422919, w561525.w370283, w561525.w542873, w561525.w319795]
    generalize (w561525.up b).1 ⬝ᵥ l.2 - (w561525.up b).2 ⬝ᵥ l.1 = k
    rw [ex, ← exp_nat_mul, ← exp_int_mul_two_pi_mul_I (2 * k)]
    congr 1
    push_cast
    field_simp
    ring
  obtain ⟨d, B, d₀, t, e⟩ := w402069 w976298 z (v422919 M l)
  refine ⟨1, d, one_ne_zero, d₀, B, t, fun r => ?_⟩
  rcases r with b | b
  · change _ = (1 : ℂ) • ((1 : ℂ) • w899672 M _ (.inl b)) ᵥ* _
    rw [w071254 w976298, w071254 w976298, one_smul, one_smul, smul_vecMul, ← (e _).1]
  · change _ = d • ((ex (sym (v749107 b) (v422919 M l)) * η b) • w899672 M _ (.inr (σ b))) ᵥ* _
    rw [w177509 w976298, w177509 w976298, mul_smul, ← w908846, (e _).2]
    simp only [smul_vecMul, smul_smul]
    congr 1
    ring

end w595962
