module

public import P.M09698
public import P.M54702

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w482768

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

private def w487208 (sc : w816080) (w743664 : sc.T ^ 3 ≤ sc.G) (he : sc.e ≤ (sc.T ^ 5)⁻¹) : w816080 where
  ω := sc.ω
  n := sc.n
  T := sc.T ^ 3
  e := sc.e * sc.T ^ 2
  τ := sc.τ
  G := sc.G
  lo := sc.lo
  Y := sc.Y
  w694196 := sc.w694196
  w098468 := sc.w098468
  w746105 := by
    have h1 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
    have h3 : sc.T ≤ sc.T ^ 3 := le_self_pow₀ h1 (by norm_num)
    linarith [sc.w746105]
  w487912 := by
    have h1 : (100 : ℝ) ≤ sc.T := sc.w487912
    exact h1.trans (le_self_pow₀ (by linarith) (by norm_num))
  w935568 := w743664
  w126749 := mul_pos sc.w126749 (by have := sc.w487912; positivity)
  w174030 := by
    have w404670 : 0 < sc.T := by linarith [sc.w487912]
    rw [show sc.T ^ 5 = sc.T ^ 3 * sc.T ^ 2 by ring, mul_inv] at he
    have h2 : 0 < sc.T ^ 2 := by positivity
    calc sc.e * sc.T ^ 2 ≤ (sc.T ^ 3)⁻¹ * (sc.T ^ 2)⁻¹ * sc.T ^ 2 := mul_le_mul_of_nonneg_right he h2.le
      _ = 1 / sc.T ^ 3 := by field_simp
  w282656 := sc.w282656
  w840497 := by
    have w404670 : 0 < sc.T := by linarith [sc.w487912]
    have e1 : sc.e * sc.T ^ 2 / sc.T ^ 3 = sc.e / sc.T := by field_simp
    rw [e1]
    exact sc.w840497
  w659948 := by
    have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
    have w736210 : 0 ≤ sc.G := by linarith [sc.w935568, sc.w487912]
    have h2 : (1 : ℝ) ≤ sc.T ^ 2 := one_le_pow₀ w857782
    have hd : sc.G / (sc.e * sc.T ^ 2) ≤ sc.G / sc.e := by
      apply div_le_div_of_nonneg_left w736210 sc.w126749
      nlinarith [sc.w126749]
    exact le_trans (pow_le_pow_left₀ (div_nonneg w736210 (mul_pos sc.w126749 (by positivity)).le) hd 20) sc.w659948

private theorem w800759 {w : w883580.w178017} {sc sc' : w816080} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.w514595 sc q a) (J' : w.w514595 sc' q a) (h : J'.Y = J.Y) :
    J'.tow223076.tow889322 = J.tow223076.tow889322 := by
  unfold w883580.w178017.w223076.tow889322
  congr 1

private theorem w884905 (sc sc' : w816080) (h : sc'.T = sc.T ^ 3) : w648824.v670591 sc' 5 = w648824.v670591 sc 4 := by
  have w404670 : 0 ≤ sc.T := by linarith [sc.w487912]
  unfold w648824.v670591
  rw [h, ← Real.rpow_natCast, ← Real.rpow_mul w404670]
  norm_num

theorem w691204 (hH : w416668) : ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
    ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w579524 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl w202795 : ℕ),
      w991617 C c sc g ε Θ r κ m N ϖ i₀ kl w202795 →
    ∀ 𝓔 : Finset (w536022 κ m → ℤ), Function.Injective (w877402 𝓔 N) →
    ∀ w223642 : ℝ, (∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ w223642) → Real.log w223642 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, w223642 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : w536022 κ m, w.w514595 sc (Q α.2) (w437361 g i₀ kl w202795 α),
    ∀ (B : w131897 → w231710 (κ := κ) Q) (X : w131897 → w799124 𝓔 N), w369767 (v908891 B X) →
      dist ((w889322.v361912 fun α => (J α).tow223076.tow889322).Y (fun o => w345773 1 (B o) (X o)) ⊞₂
          w851296 w.A.tow058570 B)
        ((w518276 (N := N) 𝓔 fun α => (J α).tow223076.tow889322).Y X ⊞₂ w851296 w.A.tow058570 B) ≤ w648824.v670591 sc 4 := by
  obtain ⟨C₁, c₁, hS⟩ := w998115 hH
  refine ⟨C₁, 3 * c₁ + 62, ?_⟩
  intro C c hC hc w sc g hE ε Θ r κ m N _ ϖ i₀ kl w202795 w712974 𝓔 hinj w223642 w279686 w594416 Q _ hQ w869645 J B X hBX
  obtain ⟨⟨he, w665466⟩, hK, w491383, w874779, w691213, w613119, hlo, w223238, hY⟩ := hE.w654594
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w195375 : (1 : ℝ) ≤ g.β := (one_le_pow₀ w857782).trans w874779
  have w320978 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have w313674 : ∀ k, k ≤ c → sc.T ^ k ≤ sc.T ^ c := fun k hk => pow_le_pow_right₀ w857782 hk
  have w185869 : ∀ k, k ≤ c → sc.e ≤ (sc.T ^ k)⁻¹ := fun k hk =>
    he.trans (inv_anti₀ (by positivity) (w313674 k hk))
  have w570746 : ∀ x : ℝ, 1 ≤ x → ∀ k, 3 * k ≤ c → (x ^ 3) ^ k ≤ x ^ c := by
    intro x hx k hk
    rw [← pow_mul]
    exact pow_le_pow_right₀ hx (by omega)
  have w965474 : (g.β * sc.T ^ 3) ^ c₁ ≤ (g.β * sc.T) ^ c := by
    have h1 : g.β * sc.T ^ 3 ≤ (g.β * sc.T) ^ 3 := by
      rw [mul_pow]
      have : g.β ≤ g.β ^ 3 := le_self_pow₀ w195375 (by norm_num)
      exact mul_le_mul_of_nonneg_right this (by positivity)
    exact (pow_le_pow_left₀ (by positivity) h1 c₁).trans (w570746 _ w320978 c₁ (by omega))
  have w743664 : sc.T ^ 3 ≤ sc.G := by
    have h1 : sc.T ^ 3 ≤ (g.β * sc.T) ^ 3 :=
      pow_le_pow_left₀ w404670.le (by nlinarith) 3
    exact h1.trans ((pow_le_pow_right₀ w320978 (by omega : 3 ≤ c)).trans hE.w641148)
  have w337467 : sc.e ≤ (sc.T ^ 5)⁻¹ := w185869 5 (by omega)
  set sc' := w487208 sc w743664 w337467 with w553095
  have hT' : sc'.T = sc.T ^ 3 := rfl
  have w681963 : sc'.e = sc.e * sc.T ^ 2 := rfl
  have w251178 : ∀ k, 3 * k + 2 ≤ c → sc.e * sc.T ^ 2 ≤ ((sc.T ^ 3) ^ k)⁻¹ := by
    intro k hk
    have h1 := w185869 (3 * k + 2) (by omega)
    have h2 : (0 : ℝ) < sc.T ^ 2 := by positivity
    calc sc.e * sc.T ^ 2 ≤ (sc.T ^ (3 * k + 2))⁻¹ * sc.T ^ 2 := mul_le_mul_of_nonneg_right h1 h2.le
      _ = ((sc.T ^ 3) ^ k)⁻¹ := by
        rw [pow_add, ← pow_mul, mul_inv]
        field_simp
  have w453413 : w579524 c₁ sc' g := by
    refine ⟨⟨⟨?_, w665466⟩, ?_, ?_, ?_, ?_, ?_, hlo, ?_, hY⟩, ?_, ?_, ?_⟩
    · exact w251178 c₁ (by omega)
    · show (g.K : ℝ) ≤ sc.T ^ 3
      exact hK.trans (le_self_pow₀ w857782 (by norm_num))
    · show Real.exp (g.K * g.η) ≤ sc.T ^ 3
      exact w491383.trans (le_self_pow₀ w857782 (by norm_num))
    · show (sc.T ^ 3) ^ c₁ ≤ g.β
      exact (w570746 _ w857782 c₁ (by omega)).trans w874779
    · exact w965474.trans w691213
    · exact w965474.trans w613119
    · show sc.ω.v820467 ⌊sc.lo⌋₊ ((sc.T ^ 3) ^ c₁)⁻¹
      intro P hP
      obtain ⟨h1, h2⟩ := w223238 P hP
      refine ⟨h1, h2.trans ?_⟩
      have hl : (0 : ℝ) ≤ (⌊sc.lo⌋₊ : ℝ) := Nat.cast_nonneg _
      have hi : (sc.T ^ c)⁻¹ ≤ ((sc.T ^ 3) ^ c₁)⁻¹ :=
        inv_anti₀ (by positivity) (w570746 _ w857782 c₁ (by omega))
      nlinarith
    · exact w965474.trans hE.w641148
    · show sc.G ^ c₁ ≤ sc.ω.Λ
      have w417284 : (1 : ℝ) ≤ sc.G := by linarith [sc.w935568]
      exact (pow_le_pow_right₀ w417284 (by omega : c₁ ≤ c)).trans hE.w659948
    · obtain ⟨h1, h2, h3⟩ := hE.w350050
      refine ⟨?_, ?_, ?_⟩
      · show (10 : ℝ) ^ 5000 ≤ sc.T ^ 3
        exact h1.trans (le_self_pow₀ w857782 (by norm_num))
      · show (sc.n : ℝ) * Real.log sc.Y ≤ (sc.T ^ 3) ^ (1 / 1000 : ℝ)
        exact h2.trans (Real.rpow_le_rpow w404670.le (le_self_pow₀ w857782 (by norm_num)) (by norm_num))
      · show sc.e * sc.T ^ 2 ≤ (sc.T ^ 3) ^ (-20 : ℝ)
        rw [Real.rpow_neg (by positivity), show ((20 : ℝ)) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact w251178 20 (by omega)
  have w120293 : w991617 C₁ c₁ sc' g ε Θ r κ m N ϖ i₀ kl w202795 := by
    refine { w712974 with w655083 := ?_, w241964 := ?_, w265841 := ?_ }
    · exact le_trans (by exact_mod_cast hC) w712974.w655083
    · show Θ ^ c₁ ≤ sc.T ^ 3
      have w650868 : (1 : ℝ) ≤ Θ := by linarith [w712974.w076532]
      exact ((pow_le_pow_right₀ w650868 (by omega : c₁ ≤ c)).trans w712974.w241964).trans (le_self_pow₀ w857782 (by norm_num))
    · show ((C₁ : ℝ) / ε) ^ r * (sc.T ^ 3) ^ c₁ ≤ N
      have hε := w712974.ε_pos
      have h1 : ((C₁ : ℝ) / ε) ^ r ≤ ((C : ℝ) / ε) ^ r :=
        pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (by exact_mod_cast hC) hε.le) r
      have h2 := w570746 _ w857782 c₁ (by omega)
      exact le_trans (mul_le_mul h1 h2 (by positivity) (by positivity)) w712974.w265841
  have hQ' : ∀ i, w223642 * sc'.T ^ c₁ ≤ Q i := by
    intro i
    show w223642 * (sc.T ^ 3) ^ c₁ ≤ Q i
    rcases le_or_gt 0 w223642 with h0 | h0
    · exact (mul_le_mul_of_nonneg_left (w570746 _ w857782 c₁ (by omega)) h0).trans (hQ i)
    · have : w223642 * (sc.T ^ 3) ^ c₁ < 0 := mul_neg_of_neg_of_pos h0 (by positivity)
      exact this.le.trans (Nat.cast_nonneg _)
  have w895695 : ∀ i, Real.log (Q i) ≤ sc'.T ^ (1 / 1000 : ℝ) / 2 := by
    intro i
    show Real.log (Q i) ≤ (sc.T ^ 3) ^ (1 / 1000 : ℝ) / 2
    have h := Real.rpow_le_rpow w404670.le (le_self_pow₀ w857782 (by norm_num) : sc.T ≤ sc.T ^ 3)
      (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    linarith [w869645 i]
  have w513829 : ∀ α : w536022 κ m, ∃ J' : w.w514595 sc' (Q α.2) (w437361 g i₀ kl w202795 α), J'.Y = (J α).Y := by
    intro α
    refine w883580.w178017.w514595.v746314 w (J α) rfl rfl rfl rfl ?_ ?_ le_rfl le_rfl (J α).hat
    · show sc.T ≤ sc.T ^ 3
      exact le_self_pow₀ w857782 (by norm_num)
    · show sc.e ≤ sc.e * sc.T ^ 2
      exact le_mul_of_one_le_right sc.w126749.le (one_le_pow₀ w857782)
  choose J' hJ' using w513829
  have w887369 : (fun α => (J' α).tow223076.tow889322) = (fun α => (J α).tow223076.tow889322) :=
    funext fun α => w800759 (J α) (J' α) (hJ' α)
  have key := hS w sc' g w453413 ε Θ r κ m N ϖ i₀ kl w202795 w120293 𝓔 hinj w223642 w279686 w594416 Q hQ' w895695 J' B X hBX
  rw [w887369, w884905 sc sc' hT'] at key
  rw [dist_comm]
  exact key

end w920300.Filter.w482768
