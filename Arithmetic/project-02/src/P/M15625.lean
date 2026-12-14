import P.M22060

noncomputable section

namespace w439130.w893729.v037641

open Module

namespace v739766

theorem v578396 (h x y a μ η r1 R G g : ℝ) (hη : 0 < η) (w387727 : η ≤ 1)
    (ha : 0 ≤ a) (hr1 : 1 ≤ r1) (hR : r1 ≤ R) (hG : G = μ * r1 + g) (hg : 0 ≤ g)
    (w373281 : μ ≤ a) (hμ : -η ≤ μ) (hx : h * r1 * x ≤ η + (μ * r1) ^ 2)
    (hy : h * y ≤ (μ + η) * g) :
    h * (x + y) ≤ a * G + η * (1 + R * (a + 1) + G + R) := by
  have h1 : h * x ≤ η + μ ^ 2 * r1 := by
    by_cases hc : h * x ≤ μ ^ 2 * r1
    · linarith
    · replace hc := (not_le.mp hc)
      have hc' : 0 ≤ h * x - μ ^ 2 * r1 := by linarith
      nlinarith [mul_nonneg (sub_nonneg.2 hr1) hc']
  have h2 : μ ^ 2 ≤ a * μ + η * (a + η) := by
    have w358774 : 0 ≤ η * (a + η) := by positivity
    by_cases hm : 0 ≤ μ
    · nlinarith [mul_nonneg hm (sub_nonneg.2 w373281)]
    · replace hm := (not_le.mp hm)
      have e1 : -μ ≤ η := by linarith
      have e2 : a - μ ≤ a + η := by linarith
      have w694113 : 0 ≤ a - μ := by linarith
      nlinarith [mul_le_mul e1 e2 w694113 hη.le]
  have hr0 : 0 ≤ r1 := by linarith
  have h3 : μ ^ 2 * r1 ≤ a * μ * r1 + R * (η * (a + η)) := by
    have w358774 : 0 ≤ η * (a + η) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h2 hr0, mul_le_mul_of_nonneg_right hR w358774]
  have h4 : (μ + η) * g ≤ a * g + η * g := by nlinarith [mul_le_mul_of_nonneg_right w373281 hg]
  have h5 : η * g ≤ η * (G + η * R) := by
    have : g ≤ G + η * R := by nlinarith [mul_le_mul_of_nonneg_left hR hη.le]
    exact mul_le_mul_of_nonneg_left this hη.le
  have w221876 : 0 ≤ R := by linarith
  have w911673 : η * (η * R) ≤ η * R := by
    have : η * R ≤ R := by nlinarith [mul_le_mul_of_nonneg_right w387727 w221876]
    nlinarith [mul_le_mul_of_nonneg_left this hη.le]
  have h7 : R * (η * (a + η)) ≤ η * (R * (a + 1)) := by
    have : a + η ≤ a + 1 := by linarith
    have := mul_le_mul_of_nonneg_left this (mul_nonneg w221876 hη.le)
    nlinarith
  nlinarith

variable {K W N : Type} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup N] [Module ℚ N]

theorem w423351 (Z : w626514 K W N) (A A₁ : Submodule K W) :
    v201174 Z 0 A ⊤ = v201174 Z 0 A A₁ + v201174 Z 0 A₁ ⊤ := by
  simp only [v201174, map_sub, zero_mul, add_zero]
  ring

theorem w987918 (Z : w626514 K W N) (w512847 : Z.v602443) (A : Submodule K W) :
    0 ≤ v201174 Z 0 A ⊤ := by
  have := w512847.pos A
  simp only [v201174, map_sub, zero_mul, add_zero]
  linarith

theorem v044035 (hI : v185394) (hF : w836705) (Z : w626514 K W N) (w512847 : Z.v602443) :
    ∀ k : ℕ, ∀ A : Submodule K W, finrank K W - finrank K A = k → ∀ a : ℝ,
      (∀ A'', A ≤ A'' → v201174 Z 0 A A'' ≤ a * v857391 A A'') →
        Z.B Z.H Z.H * (Z.ch ⊤ - Z.ch A) ≤ a * v201174 Z 0 A ⊤ := by
  have := w512847.fin
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro A hk a hA
  by_cases htop : A = ⊤
  · subst htop
    simp [v201174]
  obtain ⟨_, hs, -, -⟩ := hI K W N Z w512847
  have hlt : A < ⊤ := lt_top_iff_ne_top.2 htop
  have w052411 : finrank K A < finrank K (⊤ : Submodule K W) :=
    Submodule.finrank_lt_finrank_of_lt hlt
  have hR1 : 1 ≤ v857391 A (⊤ : Submodule K W) := by
    have : (finrank K A : ℝ) + 1 ≤ finrank K (⊤ : Submodule K W) := by
      exact_mod_cast Nat.succ_le_of_lt w052411
    simp only [v857391]
    linarith
  have w736210 := w987918 Z w512847 A
  have ha : 0 ≤ a := by
    by_contra hneg
    replace hneg := not_le.mp hneg
    have h1 := hA ⊤ le_top
    have := mul_neg_of_neg_of_pos hneg (by linarith : (0 : ℝ) < v857391 A ⊤)
    linarith
  set R := v857391 A (⊤ : Submodule K W) with w726349
  set G := v201174 Z 0 A ⊤ with w281082
  set w176945 : ℝ := 1 + R * (a + 1) + G + R with hKc
  have hK : 0 < w176945 := by
    have : 0 ≤ R * (a + 1) := by positivity
    linarith
  apply le_of_forall_pos_le_add
  intro ε hε
  set η := min 1 (ε / w176945) with w978582
  have hη : 0 < η := lt_min one_pos (div_pos hε hK)
  have w387727 : η ≤ 1 := min_le_left _ _
  have w705177 : η * w176945 ≤ ε := by
    have : η ≤ ε / w176945 := min_le_right _ _
    exact (le_div_iff₀ hK).1 this
  obtain ⟨A₁, μ, hA₁, w375690, hμ, -, w974735, hdisc⟩ := hF K W N Z w512847 A htop η hη
  have w179759 : finrank K A < finrank K A₁ := Submodule.finrank_lt_finrank_of_lt hA₁
  have w671499 : finrank K A₁ ≤ finrank K W := Submodule.finrank_le A₁
  have hr1 : 1 ≤ v857391 A A₁ := by
    have : (finrank K A : ℝ) + 1 ≤ finrank K A₁ := by
      exact_mod_cast Nat.succ_le_of_lt w179759
    simp only [v857391]
    linarith
  have hrR : v857391 A A₁ ≤ R := by
    have : (finrank K A₁ : ℝ) ≤ finrank K (⊤ : Submodule K W) := by
      exact_mod_cast Submodule.finrank_mono (le_top : A₁ ≤ ⊤)
    simp only [w726349, v857391]
    linarith
  have w680186 := ih (finrank K W - finrank K A₁) (by omega) A₁ rfl (μ + η) w974735
  have w373281 : μ ≤ a := by
    have h1 := hA A₁ hA₁.le
    rw [w375690] at h1
    exact le_of_mul_le_mul_right h1 (by linarith)
  have hidx := hs 0 le_rfl (Z.c A₁ - Z.c A)
  simp only [mul_zero, zero_mul, add_zero] at hidx
  have w375064 : Z.B Z.H (Z.c A₁ - Z.c A) = μ * v857391 A A₁ := by
    rw [← w375690]
    simp only [v201174, zero_mul, add_zero]
  rw [w375064] at hidx
  have hx : Z.B Z.H Z.H * v857391 A A₁ * (Z.ch A₁ - Z.ch A) ≤ η + (μ * v857391 A A₁) ^ 2 := by
    simp only [w739387] at hdisc
    nlinarith
  have hg0 := w987918 Z w512847 A₁
  have w468081 : G = μ * v857391 A A₁ + v201174 Z 0 A₁ ⊤ := by
    rw [w281082, w423351 Z A A₁, w375690]
  have key := v578396 (Z.B Z.H Z.H) (Z.ch A₁ - Z.ch A) (Z.ch ⊤ - Z.ch A₁) a μ η (v857391 A A₁) R G
    (v201174 Z 0 A₁ ⊤) hη w387727 ha hr1 hrR w468081 hg0 w373281 hμ hx w680186
  have : Z.ch A₁ - Z.ch A + (Z.ch ⊤ - Z.ch A₁) = Z.ch ⊤ - Z.ch A := by ring
  rw [this] at key
  linarith

end v739766

theorem v739766 : w695735 := by
  intro hI hF K W N _ _ _ _ _ Z w512847 A a hA
  exact v739766.v044035 hI hF Z w512847 _ A rfl a hA

end w439130.w893729.v037641
