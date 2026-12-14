module
public import P.M33148
public import P.M24290

@[expose] public section

noncomputable section
namespace w439130.v648205.w626428
namespace w400656
open MvPolynomial

theorem w433163 (a : ℝ) (ha : Irrational a) (w795580 : (minpoly ℚ a).natDegree = 2)
    (w986391 : v774914) : ∃ w954241 : ℝ, 0 ≤ w954241 ∧ ∀ (s t w l : ℝ) (T : Finset (ℤ × ℤ)), 0 ≤ w → 1 ≤ l →
      (∀ z ∈ T, |(z.1 : ℝ) - a * z.2 - s| ≤ w ∧ |(z.2 : ℝ) - t| ≤ l) →
        (T.card : ℝ) ≤ w954241 * (1 + l * (w + w)) := by
  obtain ⟨w954241, w784561⟩ := w986391 a 1 ha (by rw [w795580])
  have hR : ∀ (s t w l : ℝ) (T : Finset (ℤ × ℤ)), 0 ≤ w → 1 ≤ l →
      (∀ z ∈ T, |(z.1 : ℝ) - a * z.2 - s| ≤ w ∧ |(z.2 : ℝ) - t| ≤ l) →
        (T.card : ℝ) ≤ w954241 * (1 + l * (w + w)) := by
    intro s t w l T hw hl hT
    have h := w784561 s t w l T hw hl hT
    simpa using h
  refine ⟨w954241, ?_, hR⟩
  have h := hR 0 0 0 1 ∅ le_rfl le_rfl (by simp)
  simpa using h

theorem w071853 (a b κ B u v : ℝ) (w573381 : v ≤ 2 * B) (hκ : 0 ≤ κ) (hu : |u - a * v| ≤ κ * v) :
    |u - a * v - b| ≤ 2 * κ * B + |b| := by
  have h1 : |u - a * v - b| ≤ |u - a * v| + |b| := abs_sub _ _
  nlinarith

theorem v655071 (F : MvPolynomial (Fin 2) ℝ) (k : ℕ) (a b a' b' κ w779472 Γ : ℝ) (hk : 2 ≤ k)
    (ha : Irrational a) (w795580 : (minpoly ℚ a).natDegree = 2) (w437290 : a' ≠ a) (hκ : 0 < κ)
    (hκ₁ : κ ≤ 1 / 4) (w958848 : κ ≤ |a' - a| / 4)
    (hsupp : ∀ m ∈ F.support, (m 0 + m 1 < 2 * k ∨ (m 0 = k ∧ m 1 = k)) ∧ ¬ (m 0 + 1 = k ∧ m 1 = k))
    (htop : ∃ m ∈ F.support, m 0 = k ∧ m 1 = k) (w046396 : w615837) (w986391 : v774914) :
    ∃ C : ℝ, ∀ (y B : ℝ) (T : Finset (ℤ × ℤ)), 1 ≤ y → 1 ≤ B →
      (∀ z ∈ T, B ≤ (z.2 : ℝ) ∧ (z.2 : ℝ) ≤ 2 * B ∧ |(z.1 : ℝ) - a * z.2| ≤ κ * z.2 ∧
        |(z.1 : ℝ) - a * z.2 - b| * z.2 ≤ w779472 * y ^ 49 ∧
        |eval ![(z.1 : ℝ) - a * z.2 - b, (z.1 : ℝ) - a' * z.2 - b'] ((pderiv 0)^[k - 2] F)| ≤
          Γ * B ^ (k - 2) * y ^ 49) →
      (T.card : ℝ) ≤ C * y ^ 42 := by
  obtain ⟨w954241, w110525, hR⟩ := w433163 a ha w795580 w986391
  obtain ⟨K, B₀, w189078, hK, hcc⟩ :=
    w211977 F k a b a' b' κ w779472 Γ w954241 hk w437290 hκ hκ₁ w958848 hsupp htop w046396 hR
  obtain ⟨C₄, w538917⟩ := w305250 (w779472 / K) 17
  have w318686 : 1 ≤ C₄ := by
    obtain ⟨J, -, w513829⟩ := w538917 1 le_rfl
    have : (0 : ℝ) ≤ J := J.cast_nonneg
    linarith
  set l₀ : ℝ := max 1 B₀ with hl₀
  set w₀ : ℝ := 2 * κ * l₀ + |b| with hw₀
  have w677123 : 1 ≤ l₀ := le_max_left _ _
  have w183114 : 0 ≤ w₀ := by positivity
  set A₁ : ℝ := w954241 * (1 + l₀ * (w₀ + w₀))
  set A₂ : ℝ := w954241 * (1 + 2 * K)
  set A₃ : ℝ := 2 * C₄ * max w189078 0
  have hA₁ : 0 ≤ A₁ := by positivity
  have hA₂ : 0 ≤ A₂ := by positivity
  have w122372 : 0 ≤ A₃ := by positivity
  refine ⟨A₁ + A₂ + A₃, fun y B T hy hB hT => ?_⟩
  have hy0 : 0 < y := by linarith
  have w810681 : 1 ≤ y ^ 42 := one_le_pow₀ hy
  have hB0 : 0 < B := by linarith
  by_cases hBs : B < B₀
  · have h1 : (T.card : ℝ) ≤ A₁ := by
      refine hR b (3 * B / 2) w₀ l₀ T w183114 w677123 fun z hz => ?_
      obtain ⟨h1, h2, h3, -⟩ := hT z hz
      have hs := w071853 a b κ B z.1 z.2 h2 hκ.le h3
      have w222776 : B ≤ l₀ := le_trans hBs.le (le_max_right _ _)
      refine ⟨by nlinarith, ?_⟩
      rw [abs_le]
      constructor <;> linarith
    nlinarith
  · push Not at hBs
    obtain ⟨J, hJ1, hJ2⟩ := w538917 y hy
    have w146636 : 0 < K * y ^ 32 := by positivity
    have w645331 : 0 < K * y ^ 32 / B := by positivity
    have w137697 := w856833 T (fun z => (z.1 : ℝ) - a * z.2 - b) (K * y ^ 32 / B)
      (w954241 * (1 + 2 * K * y ^ 32)) (max w189078 0 * y ^ 41) J w645331 ?_ ?_ ?_
    · have w513829 : ((J : ℝ) + 1) ≤ C₄ * y := hJ2
      have w429646 : y ^ 32 ≤ y ^ 42 := pow_le_pow_right₀ hy (by norm_num)
      have hQ : 0 ≤ max w189078 0 * y ^ 41 := by positivity
      have e1 : w954241 * (1 + 2 * K * y ^ 32) ≤ A₂ * y ^ 42 := by
        have : 1 + 2 * K * y ^ 32 ≤ (1 + 2 * K) * y ^ 42 := by nlinarith
        calc w954241 * (1 + 2 * K * y ^ 32) ≤ w954241 * ((1 + 2 * K) * y ^ 42) :=
              mul_le_mul_of_nonneg_left this w110525
          _ = A₂ * y ^ 42 := by ring
      have e2 : 2 * ((J : ℝ) + 1) * (max w189078 0 * y ^ 41) ≤ A₃ * y ^ 42 := by
        calc 2 * ((J : ℝ) + 1) * (max w189078 0 * y ^ 41) ≤ 2 * (C₄ * y) * (max w189078 0 * y ^ 41) := by
              gcongr
          _ = A₃ * y ^ 42 := by ring
      have w694113 : 0 ≤ A₁ * y ^ 42 := by positivity
      calc (T.card : ℝ) ≤ w954241 * (1 + 2 * K * y ^ 32) + 2 * ((J : ℝ) + 1) * (max w189078 0 * y ^ 41) := by
            exact_mod_cast w137697
        _ ≤ (A₁ + A₂ + A₃) * y ^ 42 := by nlinarith
    · intro z hz
      obtain ⟨h1, -, -, h4, -⟩ := hT z hz
      have w573381 : (0 : ℝ) < z.2 := by linarith
      have hCs : 0 ≤ w779472 * y ^ 49 := le_trans (by positivity) h4
      rw [show K * y ^ 32 / B * 2 ^ (J + 1) = K * y ^ 32 * 2 ^ (J + 1) / B by ring, lt_div_iff₀ hB0]
      have e1 : |(z.1 : ℝ) - a * z.2 - b| * B ≤ w779472 * y ^ 49 :=
        le_trans (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) h4
      have e2 : w779472 * y ^ 49 = w779472 / K * y ^ 17 * (K * y ^ 32) := by
        field_simp
      have w694113 : w779472 / K * y ^ 17 * (K * y ^ 32) < 2 ^ (J + 1) * (K * y ^ 32) :=
        mul_lt_mul_of_pos_right hJ1 w146636
      linarith
    · refine le_trans (hR b (3 * B / 2) (K * y ^ 32 / B) B _ w645331.le hB fun z hz => ?_) (le_of_eq ?_)
      · rw [Finset.mem_filter] at hz
        obtain ⟨h1, h2, -⟩ := hT z hz.1
        refine ⟨hz.2.le, ?_⟩
        rw [abs_le]
        constructor <;> linarith
      · congr 1
        field_simp
        ring
    · intro σ hσ
      constructor
      · refine le_trans (hcc y B σ 1 _ hy hBs hB hσ (Or.inl rfl) fun z hz => ?_) ?_
        · rw [Finset.mem_filter] at hz
          obtain ⟨h1, h2, h3, h4, h5⟩ := hT z hz.1
          exact ⟨h1, h2, h3, h4, h5, by linarith [hz.2.1], by linarith [hz.2.2]⟩
        · gcongr
          exact le_max_left _ _
      · refine le_trans (hcc y B σ (-1) _ hy hBs hB hσ (Or.inr rfl) fun z hz => ?_) ?_
        · rw [Finset.mem_filter] at hz
          obtain ⟨h1, h2, h3, h4, h5⟩ := hT z hz.1
          exact ⟨h1, h2, h3, h4, h5, by linarith [hz.2.1], by linarith [hz.2.2]⟩
        · gcongr
          exact le_max_left _ _

end w400656
end w439130.v648205.w626428
