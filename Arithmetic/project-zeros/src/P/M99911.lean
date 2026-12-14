module
public import P.M93831
public import P.M33631
public import P.M23600
public import P.M01786
public import P.M17259
public import P.M48199

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300

open w883580 w357961 w357961.w080701 w903466

theorem w006634 (hH : w416668) : ∀ c₁ : ℕ, ∃ c₂ c : ℕ, ∀ (w : w178017) (sc : w816080) (g : w566519) (S z : ℝ),
    w698470 c sc g S z → ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card σ : ℝ) ≤ S →
    ∀ (a : σ → ℕ → ℝ → ℝ≥0), (∀ α, g.w616240 (a α)) →
    ∀ (q : σ → ℕ) [∀ α, NeZero (q α)], (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q α) →
      (∀ α, Real.log (q α) ≤ z) →
    ∀ (J : ∀ α, w.w514595 sc (q α) (a α)) (X : ∀ α, w131897 → ZMod (q α)), w369767 (fun ω α => X α ω) →
      w.v090508 (w.v377735 J X) (S ^ c₂) (g.β * S ^ c₂) (S ^ c₁)⁻¹ := by
  intro c₁
  obtain ⟨cH, w702812⟩ := hH (c₁ + 2)
  refine ⟨2 * cH + c₁ + 8, 3 * cH + 4 * c₁ + 60, ?_⟩
  intro w sc g S z hM σ _ _ hσ a ha q _ hq hlq J X hX
  classical
  obtain ⟨⟨w251178, -⟩, hW⟩ := hM.w654594
  have w088852 : (100 : ℝ) ≤ S := hM.w297860.trans hM.w687568
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have w871604 : ∀ k : ℕ, (0 : ℝ) < S ^ k := fun k => pow_pos hS0 k
  have hST : S ≤ sc.T := (le_self_pow₀ hS1 (by omega)).trans hM.w247389
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  obtain ⟨h1, h2, h3, h4, h5, w911673, h7, w376869⟩ := hW
  have w195375 : 1 ≤ g.β := (one_le_pow₀ w857782).trans h3
  have w866090 : 1 ≤ g.β * S := one_le_mul_of_one_le_of_one_le w195375 hS1
  have w236181 : g.β * S ≤ g.β * sc.T := mul_le_mul_of_nonneg_left hST (by linarith)
  have hpc : (g.β * S) ^ (3 * cH + 4 * c₁ + 60) ≤ (g.β * sc.T) ^ (3 * cH + 4 * c₁ + 60) :=
    pow_le_pow_left₀ (by positivity) w236181 _
  have hSc : S ^ (3 * cH + 4 * c₁ + 60) ≤ sc.T ^ (3 * cH + 4 * c₁ + 60) := pow_le_pow_left₀ hS0.le hST _
  have w328628 : w386538 (3 * cH + 4 * c₁ + 60) sc g S := by
    refine ⟨hM.w755441, hM.w419725.trans (by linarith), hSc.trans h3, hpc.trans h4, hpc.trans h5, w911673,
      fun P hP => ?_, w376869⟩
    obtain ⟨hl, hr⟩ := h7 P hP
    refine ⟨hl, hr.trans ?_⟩
    have : (sc.T ^ (3 * cH + 4 * c₁ + 60))⁻¹ ≤ (S ^ (3 * cH + 4 * c₁ + 60))⁻¹ := inv_anti₀ (w871604 _) hSc
    gcongr
  have hW' : w386538 cH sc g S := w386538.w635123 w328628 hS1 (by omega)
  obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.w654244]; norm_num)
  have hY : 0 ≤ sc.Y := le_trans (by positivity) (sc.w694196 P hP).2
  have w827815 : (S / S⁻¹) ^ 20 ≤ sc.ω.Λ := by
    rw [div_inv_eq_mul, ← pow_two, ← pow_mul]
    calc S ^ (2 * 20) ≤ (g.β * S) ^ (2 * 20) := pow_le_pow_left₀ hS0.le (le_mul_of_one_le_left hS0.le w195375) _
      _ ≤ (g.β * S) ^ (3 * cH + 4 * c₁ + 60) := pow_le_pow_right₀ w866090 (by omega)
      _ ≤ _ := hpc.trans h5
  let sc' : w816080 :=
    { ω := sc.ω, n := sc.n, T := S, e := S⁻¹, τ := (S⁻¹ / S) ^ 4, G := S, lo := sc.lo, Y := sc.Y,
      w694196 := sc.w694196, w098468 := sc.w098468, w746105 := hM.w746105.trans hM.w687568, w487912 := w088852,
      w935568 := le_rfl, w126749 := inv_pos.2 hS0, w174030 := (one_div S).ge, w282656 := by positivity,
      w840497 := le_rfl, w659948 := w827815 }
  have w202463 : w386538 cH sc' g sc'.T := hW'
  have w046396 : ∀ α, sc'.Y ^ sc'.n * (g.β * sc'.T) ^ cH ≤ q α := fun α => by
    have hp : (g.β * S) ^ cH ≤ (g.β * sc.T) ^ (3 * cH + 4 * c₁ + 60) :=
      (pow_le_pow_right₀ w866090 (by omega)).trans hpc
    exact (mul_le_mul_of_nonneg_left hp (pow_nonneg hY _)).trans (hq α)
  have w354342 : ∀ α, (q α : ℝ) ≤ Real.exp sc'.T := fun α => by
    have w190203 : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
    exact (Real.log_le_iff_le_exp w190203).1 ((hlq α).trans hM.w687568)
  have K : ∀ α, w.w223076 sc.ω (q α) sc.n (a α) (S ^ cH) (g.β * S ^ cH) (S ^ (c₁ + 2))⁻¹
      (S ^ (4 * (c₁ + 2) + 4))⁻¹ (S ^ (c₁ + 2))⁻¹ := fun α =>
    Classical.choice (w702812 w sc' g w202463 (a α) (q α) (J α).w321324 (ha α) (J α).le_one (w046396 α) (w354342 α))
  have he0 : 0 < sc.e := sc.w126749
  have he1 : sc.e ≤ 1 := sc.w174030.trans (by rw [div_le_one (by linarith)]; exact w857782)
  have w748464 : sc.e ≤ (S ^ (4 * (c₁ + 2) + 4))⁻¹ :=
    calc sc.e ≤ (sc.T ^ (3 * cH + 4 * c₁ + 60))⁻¹ := w251178
      _ ≤ (S ^ (3 * cH + 4 * c₁ + 60))⁻¹ := inv_anti₀ (w871604 _) hSc
      _ ≤ (S ^ (4 * (c₁ + 2) + 4))⁻¹ := inv_anti₀ (w871604 _) (pow_le_pow_right₀ hS1 (by omega))
  have w355395 : sc.τ ≤ (S ^ (4 * (c₁ + 2) + 4))⁻¹ := by
    have hr : sc.e / sc.T ≤ sc.e := div_le_self he0.le w857782
    have hr0 : 0 ≤ sc.e / sc.T := by positivity
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.w840497
      _ ≤ sc.e / sc.T := pow_le_of_le_one hr0 (hr.trans he1) (by norm_num)
      _ ≤ sc.e := hr
      _ ≤ _ := w748464
  have w516190 : sc.e ≤ ((S ^ (c₁ + 2))⁻¹) ^ 2 := by
    rw [inv_pow, ← pow_mul]
    exact w748464.trans (inv_anti₀ (w871604 _) (pow_le_pow_right₀ hS1 (by omega)))
  have w426436 : (S ^ (c₁ + 2))⁻¹ ≤ 1 / 10 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by have := le_self_pow₀ hS1 (by omega : c₁ + 2 ≠ 0); linarith)
  have w446405 : (0 : ℝ) < (S ^ (c₁ + 2))⁻¹ := inv_pos.2 (w871604 _)
  have hR : S ^ cH ≤ sc.G :=
    (pow_le_pow_right₀ hS1 (by omega : cH ≤ 3 * cH + 4 * c₁ + 60)).trans (hM.w247389.trans sc.w935568)
  have hB : g.β * S ^ cH ≤ sc.G :=
    calc g.β * S ^ cH ≤ (g.β * S) ^ (cH + 1) := by
          rw [mul_pow]
          exact mul_le_mul (le_self_pow₀ w195375 (by omega)) (pow_le_pow_right₀ hS1 (by omega)) (by positivity)
            (by positivity)
      _ ≤ (g.β * S) ^ (3 * cH + 4 * c₁ + 60) := pow_le_pow_right₀ w866090 (by omega)
      _ ≤ (g.β * sc.T) ^ (3 * cH + 4 * c₁ + 60) := hpc
      _ ≤ sc.G := hM.w919198
  have w111153 : ∀ α, w369767 (X α) := w644756 hX
  have hd : ∀ α, dist ((J α).Y (X α)) ((K α).Y (X α)) ≤ 6 * (S ^ (c₁ + 2))⁻¹ := fun α =>
    w568902.w588503 w (J α) (K α) (w111153 α) w355395 hR hB w446405 w516190 w426436 (w426436.trans (by norm_num))
  obtain ⟨N, w902749⟩ : ∃ N : ℕ, N = Fintype.card σ + 1 := ⟨_, rfl⟩
  have hN1 : (1 : ℝ) ≤ N := by rw [w902749]; push_cast; linarith [(Nat.cast_nonneg (Fintype.card σ) : (0 : ℝ) ≤ _)]
  have hN2 : (N : ℝ) ≤ 2 * S := by rw [w902749]; push_cast; linarith
  obtain ⟨w201026, w691000, w452441⟩ := w568902.w693269 (S := S) (A := S ^ cH) (β := g.β) (N := N)
    (Sc := S ^ c₁) (P := S ^ (c₁ + 2)) w088852 (one_le_pow₀ hS1) w195375 hN1 hN2 (one_le_pow₀ hS1) (pow_add S c₁ 2)
  have w509091 : 8 * ((N : ℝ) * (S ^ cH + 2)) * (N : ℝ) ^ 3 * ((N : ℝ) * (g.β * S ^ cH) + 2000 * (N : ℝ) *
      ((N : ℝ) * (S ^ cH + 2)) * Real.log (2 * ((N : ℝ) * (S ^ cH + 2)) / (S ^ (c₁ + 2))⁻¹)) / 1 ^ 3 ≤
      sc.ω.Λ := by
    rw [one_pow, div_one]
    refine (mul_le_mul_of_nonneg_left w691000 (by positivity)).trans (w452441.trans ?_)
    calc g.β * ((S ^ cH) ^ 3 * S ^ c₁ * S ^ 14) = g.β * S ^ (3 * cH + c₁ + 14) := by ring
      _ ≤ g.β ^ (3 * cH + 4 * c₁ + 60) * S ^ (3 * cH + 4 * c₁ + 60) :=
          mul_le_mul (le_self_pow₀ w195375 (by omega)) (pow_le_pow_right₀ hS1 (by omega)) (by positivity)
            (by positivity)
      _ = (g.β * S) ^ (3 * cH + 4 * c₁ + 60) := (mul_pow _ _ _).symm
      _ ≤ _ := hpc.trans h5
  obtain ⟨hA, -⟩ := w.w250156 Finset.univ (N := N) (by rw [w902749, Finset.card_univ]; omega)
    (by omega) (fun α => (K α).Y (X α)) (fun _ => 1) sc.ω (R₀ := S ^ cH) (B₀ := g.β * S ^ cH)
    (e₀ := (S ^ (c₁ + 2))⁻¹) (e₁ := 1) (S := N * (S ^ cH + 2)) (fun α _ => (K α).mean _ (w111153 α))
    (fun α _ => (K α).approx _ (w111153 α)) (fun _ _ => le_rfl) (one_le_pow₀ hS1) (by positivity) w446405
    (w426436.trans (by norm_num)) one_pos rfl w509091
  simp only [one_smul] at hA
  have w363308 : w.v377735 J X = w381257 Finset.univ fun α => (J α).Y (X α) := rfl
  have hdist : dist (w381257 Finset.univ fun α => (K α).Y (X α)) (w.v377735 J X) ≤
      (Fintype.card σ : ℝ) * (6 * (S ^ (c₁ + 2))⁻¹) := by
    rw [w363308, dist_comm]
    refine (w568902.w196889 _ _ _).trans ?_
    refine (Finset.sum_le_sum fun α _ => hd α).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  obtain ⟨y, hy, hdy⟩ := hA
  refine ⟨y, hy.mono ?_ ?_, ?_⟩
  · refine w201026.trans (le_of_eq ?_)
    ring
  · refine w691000.trans (le_of_eq ?_)
    ring
  ·
    have hsplit : (S ^ (c₁ + 2))⁻¹ = (S ^ c₁)⁻¹ * S⁻¹ * S⁻¹ := by
      rw [pow_add, pow_two, mul_inv, mul_inv, mul_assoc]
    have w846707 : 0 ≤ (S ^ c₁)⁻¹ := (inv_pos.2 (w871604 _)).le
    have w691372 : S⁻¹ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) w088852
    have w962639 : S * S⁻¹ = 1 := mul_inv_cancel₀ hS0.ne'
    have w739633 : 20 * (N : ℝ) * (S ^ (c₁ + 2))⁻¹ ≤ 40 * S * (S ^ (c₁ + 2))⁻¹ := by
      have := mul_le_mul_of_nonneg_right hN2 w446405.le
      linarith
    have hcd : (Fintype.card σ : ℝ) * (6 * (S ^ (c₁ + 2))⁻¹) ≤ 6 * S * (S ^ (c₁ + 2))⁻¹ := by
      have := mul_le_mul_of_nonneg_right hσ (by positivity : (0 : ℝ) ≤ 6 * (S ^ (c₁ + 2))⁻¹)
      linarith
    have w137697 : 46 * S * (S ^ (c₁ + 2))⁻¹ = 46 * S⁻¹ * (S ^ c₁)⁻¹ := by
      rw [hsplit]
      calc 46 * S * ((S ^ c₁)⁻¹ * S⁻¹ * S⁻¹) = 46 * (S * S⁻¹) * S⁻¹ * (S ^ c₁)⁻¹ := by ring
        _ = 46 * S⁻¹ * (S ^ c₁)⁻¹ := by rw [w962639]; ring
    have hlast : 46 * S⁻¹ * (S ^ c₁)⁻¹ ≤ (S ^ c₁)⁻¹ := by
      have := mul_le_mul_of_nonneg_right w691372 w846707
      linarith
    calc dist y (w.v377735 J X) ≤ dist y (w381257 Finset.univ fun α => (K α).Y (X α)) +
          dist (w381257 Finset.univ fun α => (K α).Y (X α)) (w.v377735 J X) := dist_triangle _ _ _
      _ ≤ 20 * (N : ℝ) * (S ^ (c₁ + 2))⁻¹ + (Fintype.card σ : ℝ) * (6 * (S ^ (c₁ + 2))⁻¹) :=
          add_le_add hdy hdist
      _ ≤ (S ^ c₁)⁻¹ := by linarith

end w920300
