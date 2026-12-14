module
public import P.M53687
public import P.M01786
public import P.M48199
public import P.M26905

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400.w816737

open w883580 w357961 w357961.w080701 w903466 w920300.w502244 w920300.v307400

private theorem w070652 {w : w883580.w178017} {Γ : Type} [Fintype Γ] (y : w889322 w Γ) {R B o ρ : ℝ}
    (h : ∀ X : w131897 → Γ, w369767 X → w.v090508 (y.Y X) R B o) (hρ : R ≤ ρ) : v477383.w790130 y ρ o := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, w357961.w080701.w032032.w124723 hu.range hρ, hd⟩

private theorem w903482 {G e N S : ℝ} (hG : 100 ≤ G) (he : 0 < e) (he1 : e ≤ 1) (hN1 : 1 ≤ N)
    (hN : N ≤ 2 * G) (hS : S = N * (G + 2)) :
    8 * S * N ^ 3 * (N * G + 2000 * N * S * Real.log (2 * S / e)) / 1 ^ 3 ≤ (G / e) ^ 20 := by
  set K := e⁻¹ with hK
  have hK1 : 1 ≤ K := one_le_inv_iff₀.2 ⟨he, he1⟩
  have w736210 : 0 ≤ G := by linarith
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have w224482 : S ≤ 4 * G ^ 2 := by
    rw [hS]; nlinarith
  have w634621 : 1 ≤ 2 * S / e := by
    rw [le_div_iff₀ he, hS]; nlinarith
  have w823810 : 0 ≤ Real.log (2 * S / e) := Real.log_nonneg w634621
  have w463900 : Real.log (2 * S / e) ≤ 8 * G ^ 2 * K := by
    refine (Real.log_le_sub_one_of_pos (by linarith)).trans ?_
    rw [div_eq_mul_inv, ← hK]
    nlinarith
  have w595136 : 0 ≤ N := by linarith
  have w534712 : G ^ 2 ≤ G ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have w833019 : (10 : ℝ) ^ 20 ≤ G ^ 10 := by
    calc (10 : ℝ) ^ 20 = 100 ^ 10 := by norm_num
      _ ≤ G ^ 10 := pow_le_pow_left₀ (by norm_num) hG 10
  have w854993 : K ≤ K ^ 20 := le_self_pow₀ hK1 (by norm_num)
  calc 8 * S * N ^ 3 * (N * G + 2000 * N * S * Real.log (2 * S / e)) / 1 ^ 3
      = 8 * S * N ^ 3 * (N * G + 2000 * N * S * Real.log (2 * S / e)) := by ring
    _ ≤ 8 * (4 * G ^ 2) * (2 * G) ^ 3 * ((2 * G) * G + 2000 * (2 * G) * (4 * G ^ 2) * (8 * G ^ 2 * K)) := by
        gcongr
    _ = 256 * G ^ 5 * (2 * G ^ 2 + 128000 * G ^ 5 * K) := by ring
    _ ≤ 256 * G ^ 5 * (130000 * G ^ 5 * K) := by
        gcongr
        nlinarith [mul_le_mul w534712 hK1 zero_le_one (by positivity : (0 : ℝ) ≤ G ^ 5)]
    _ = 33280000 * G ^ 10 * K := by ring
    _ ≤ G ^ 10 * G ^ 10 * K ^ 20 := by
        have hK0 : 0 ≤ K := by linarith
        have h1 : 33280000 * G ^ 10 * K ≤ G ^ 10 * G ^ 10 * K := by
          have : (33280000 : ℝ) ≤ G ^ 10 := by linarith
          have w268925 : 0 ≤ G ^ 10 := by positivity
          nlinarith [mul_le_mul_of_nonneg_right this (mul_nonneg w268925 hK0)]
        exact h1.trans (mul_le_mul_of_nonneg_left w854993 (by positivity))
    _ = (G / e) ^ 20 := by rw [div_eq_mul_inv, mul_pow, ← hK]; ring

theorem w061226 (hS : w416668) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl w776805 σ : Type} [Fintype Pl] [Fintype w776805] [Fintype σ] [DecidableEq σ] (e : w561867 Pl w776805 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      w780015 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.w514595 sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H → ∀ ρ : ℝ, sc.G ^ 5 ≤ ρ →
      v477383.w790130 (w479061 e (fun α => (J α).tow223076.tow889322) u) ρ (sc.T ^ c₁)⁻¹ ∧
      v477383.w790130 (w828377 e (fun α => (J α).tow223076.tow889322) u N) ρ (sc.T ^ c₁)⁻¹ := by
  obtain ⟨w870404, w673175⟩ := w614479 hS c₁
  refine ⟨max w870404 (c₁ + 2), fun c hc w sc g hR hβ Pl w776805 σ _ _ _ _ e st m l L q₀ N Q _ _ H w181343 J u hu ρ hρ => ?_⟩
  have w947525 := w673175 c (le_of_max_le_left hc) w sc g hR hβ e st m l L q₀ N Q H w181343 J u hu
  refine ⟨?_, w070652 _ w947525.2.2.2.1 hρ⟩
  have hT : 100 ≤ sc.T := sc.w487912
  have w743664 : sc.T ≤ sc.G := sc.w935568
  have w857782 : 1 ≤ sc.T := by linarith
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T := by
    refine w181343.card_le.trans ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = sc.T := Real.rpow_one _
  set w856897 := Fintype.card σ + 1 with w815254
  have w263068 : (w856897 : ℝ) ≤ sc.T + 1 := by rw [w815254]; push_cast; linarith
  have w398799 : (1 : ℝ) ≤ w856897 := by rw [w815254]; push_cast; linarith [(Nat.cast_nonneg (Fintype.card σ) : (0 : ℝ) ≤ _)]
  have he : 0 < sc.e := sc.w126749
  have he1 : sc.e ≤ 1 := sc.w174030.trans (by rw [div_le_one (by linarith)]; linarith)
  intro X hX
  have hXs : w369767 fun o => e.w381272 u (X o) := v477383.w723595 (e.w259327 u) X hX
  have w111153 : ∀ α, w369767 fun o => e.w381272 u (X o) α := fun α =>
    w644756 (X := fun α o => e.w381272 u (X o) α) hXs α
  obtain ⟨w626069, -⟩ := w.w250156 Finset.univ (N := w856897) (by rw [w815254, Finset.card_univ]; omega)
    (by rw [w815254]; omega) (fun α => (J α).Y fun o => e.w381272 u (X o) α) (fun _ => 1) sc.ω
    (fun α _ => (J α).mean _ (w111153 α)) (fun α _ => (J α).approx _ (w111153 α)) (fun _ _ => le_rfl)
    (by linarith) (by linarith) he he1 one_pos rfl
    ((w903482 (by linarith) he he1 w398799 (by linarith) rfl).trans sc.w659948)
  simp only [one_smul] at w626069
  obtain ⟨y, hy, hd⟩ := w626069
  refine ⟨y, w357961.w080701.w032032.w124723 hy.range ?_, hd.trans ?_⟩
  · have w736210 : 0 ≤ sc.G := by linarith
    have h3 : (12 : ℝ) ≤ sc.G ^    3 := by
      calc (12 : ℝ) ≤ 100 ^ 3 :=   by norm_num
        _ ≤ sc.G ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    have h5 : sc.G ^ 5 = sc.G ^    2 * sc.G ^ 3 := by ring
    have w729139 : (w856897 : ℝ) ≤ 2 * sc.G := by linarith
    have : 2 * ((w856897 : ℝ) * (sc.G + 2)) ≤ 12 * sc.G ^ 2 := by nlinarith
    refine le_trans ?_ hρ
    rw [h5]
    nlinarith [sq_nonneg sc.G]
  · have w337249 : 0 < sc.T := by linarith
    have w682459 : sc.e ≤ (sc.T ^ (c₁ + 2))⁻¹ := by
      refine hR.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 ?_))
      exact le_trans (le_max_right _ _) hc
    have w739633 : 20 * (w856897 : ℝ) ≤ sc.T ^ 2 := by nlinarith
    have hsplit : (sc.T ^ (c₁ +    2))⁻¹ * sc.T ^ 2 = (sc.T ^ c₁)⁻¹ := by
      rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
    calc 20 * (w856897 : ℝ) * sc.e ≤ sc.T ^ 2 * (sc.T ^ (c₁ + 2))⁻¹ :=
          mul_le_mul w739633 w682459 he.le (by positivity)
      _ = (sc.T ^ c₁)⁻¹ := by rw   [mul_comm, hsplit]

end w920300.v307400.w816737
