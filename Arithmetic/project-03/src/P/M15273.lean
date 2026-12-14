module
public import P.M61779
public import P.M07486
public import P.M73240

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

theorem w870290 (g : ℕ) : Fintype.card (w935068 g 2) = 4 ^ g := by
  simp only [w935068, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow]
  norm_num

theorem w060228 (g : ℕ) {c : ℝ} (hc : 0 < c) (T r : ℕ) :
    ∃ M₀ : ℕ, ∀ M : ℕ, 0 < M → M₀ ≤ M → 4 ∣ M → ∃ C : ℝ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, w149763 c τ →
      ∀ σ : w935068 g 2 → w935068 g M, w778806 σ →
        ‖w941579 M τ σ‖ * ‖w667951 M τ‖ ^ r ≤ C * ‖w593078 M τ‖ ^ T := by
  obtain ⟨M₁, K, hK, w800715⟩ := w528311 g hc
  obtain ⟨C₂, hθ⟩ := w177980 g hc
  obtain ⟨C₁, c', hc', hχ⟩ := w634585 g hc
  refine ⟨max M₁ ⌈K * T / c'⌉₊, fun M hM w140021 h4 => ?_⟩
  obtain ⟨C₃, w512983, hW⟩ := w800715 M (le_trans (le_max_left _ _) w140021)
  have w315479 : K * T / (M : ℝ) ^ 2 ≤ c' := by
    have h1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have h2 : K * T / c' ≤ M :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) w140021)
    have h3 : c' * (M : ℝ) ≤ c' * (M : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hc'.le
    rw [div_le_iff₀ hc'] at h2
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨max C₁ 0 * max C₂ 0 ^ r / C₃ ^ T, fun τ hτ σ hσ => ?_⟩
  have ht : 0 ≤ w090844 τ := Finset.sum_nonneg fun j _ => hc.le.trans (hτ.2.2.1 j)
  have w354342 : Real.exp (-c' * w090844 τ) ≤ Real.exp (-K * w090844 τ / M ^ 2) ^ T := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have : (T : ℝ) * (-K * w090844 τ / M ^ 2) = -(K * T / M ^ 2) * w090844 τ := by ring
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_right w315479 ht]
  have hχ' : ‖w941579 M τ σ‖ ≤ max C₁ 0 * Real.exp (-c' * w090844 τ) :=
    (hχ M hM h4 τ hτ σ hσ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have w425588 : ‖w667951 M τ‖ ^ r ≤ max C₂ 0 ^ r :=
    pow_le_pow_left₀ (norm_nonneg _) ((hθ M τ hτ).trans (le_max_left _ _)) r
  have hW' : (C₃ * Real.exp (-K * w090844 τ / M ^ 2)) ^ T ≤ ‖w593078 M τ‖ ^ T :=
    pow_le_pow_left₀ (by positivity) (hW τ hτ) T
  have hC₁ : 0 ≤ max C₁ 0 := le_max_right _ _
  have hC₂ : 0 ≤ max C₂ 0 := le_max_right _ _
  have w224567 : 0 < C₃ ^ T := pow_pos w512983 T
  calc ‖w941579 M τ σ‖ * ‖w667951 M τ‖ ^ r
      ≤ max C₁ 0 * Real.exp (-c' * w090844 τ) * max C₂ 0 ^ r :=
        mul_le_mul hχ' w425588 (by positivity) (mul_nonneg hC₁ (Real.exp_pos _).le)
    _ ≤ max C₁ 0 * Real.exp (-K * w090844 τ / M ^ 2) ^ T * max C₂ 0 ^ r := by gcongr
    _ = max C₁ 0 * max C₂ 0 ^ r / C₃ ^ T * (C₃ * Real.exp (-K * w090844 τ / M ^ 2)) ^ T := by
        rw [mul_pow]; field_simp
    _ ≤ max C₁ 0 * max C₂ 0 ^ r / C₃ ^ T * ‖w593078 M τ‖ ^ T :=
        mul_le_mul_of_nonneg_left hW' (by positivity)

theorem w778806.conj {M : ℕ} {σ : w935068 g 2 → w935068 g M} (hσ : w778806 σ)
    (e : Equiv.Perm (w935068 g M)) (e' : Equiv.Perm (w935068 g 2))
    (he : ∀ a s, w804087 a s → w804087 (e a) (e' s)) :
    w778806 fun s => e (σ (e'.symm s)) := fun s => by
  have h := he _ _ (hσ (e'.symm s))
  rwa [Equiv.apply_symm_apply] at h

theorem w986727 {M : ℕ} {τ τ' : Matrix (Fin g) (Fin g) ℂ} {μ : ℝ}
    (e : Equiv.Perm (w935068 g M)) (e' : Equiv.Perm (w935068 g 2))
    (hθ : ∀ a, ‖w667951 M τ a‖ = μ * ‖w667951 M τ' (e a)‖)
    (σ : w935068 g 2 → w935068 g M) :
    ‖w941579 M τ σ‖ = μ ^ 4 ^ g * ‖w941579 M τ' fun s => e (σ (e'.symm s))‖ := by
  rw [w941579, w941579, norm_prod, norm_prod, Finset.prod_congr rfl fun s _ => hθ (σ s),
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, w870290]
  congr 1
  exact Fintype.prod_equiv e' _ _ fun s => by rw [Equiv.symm_apply_apply]

theorem w192473 {ι ι' : Type*} [Fintype ι] [Fintype ι'] {x : ι → ℂ} {y : ι' → ℂ} {μ : ℝ}
    (hμ : 0 ≤ μ) (e : ι → ι') (h : ∀ a, ‖x a‖ = μ * ‖y (e a)‖) : ‖x‖ ≤ μ * ‖y‖ :=
  (pi_norm_le_iff_of_nonneg (mul_nonneg hμ (norm_nonneg _))).2 fun a => by
    rw [h a]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) hμ

theorem w428336 {M : ℕ} {τ τ' : Matrix (Fin g) (Fin g) ℂ} {μ : ℝ} (hμ : 0 < μ)
    (e : Equiv.Perm (w935068 g M))
    (hW : ∀ f : Frame g M, ‖w593078 M τ f‖ = μ ^ w277345 g * ‖w593078 M τ' (e ∘ f)‖) :
    μ ^ w277345 g * ‖w593078 M τ'‖ ≤ ‖w593078 M τ‖ := by
  have hk : 0 < μ ^ w277345 g := pow_pos hμ _
  rw [← le_div_iff₀' hk]
  refine (pi_norm_le_iff_of_nonneg (div_nonneg (norm_nonneg _) hk.le)).2 fun f => ?_
  rw [le_div_iff₀' hk]
  have hf : e ∘ (e.symm ∘ f) = f := funext fun x => e.apply_symm_apply (f x)
  have h := hW (e.symm ∘ f)
  rw [hf] at h
  rw [← h]
  exact norm_le_pi_norm _ _
theorem w525922 (h : w346751) (g T r : ℕ) (hr : 4 ^ g + r = w277345 g * T) :
    ∃ M₀ : ℕ, ∀ M : ℕ, 0 < M → M₀ ≤ M → 4 ∣ M → ∃ C : ℝ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
      ∀ σ : w935068 g 2 → w935068 g M, w778806 σ →
        ‖w941579 M τ σ‖ * ‖w667951 M τ‖ ^ r ≤ C * ‖w593078 M τ‖ ^ T := by
  obtain ⟨c, hc, w418967⟩ := h g
  obtain ⟨M₀, w140021⟩ := w060228 g hc T r
  refine ⟨M₀, fun M hM w432643 h4 => ?_⟩
  obtain ⟨C, hC⟩ := w140021 M hM w432643 h4
  refine ⟨max C 0, fun τ hτ σ hσ => ?_⟩
  obtain ⟨τ', μ, e, e', hτ', hμ, he, hθ, hW⟩ := w418967 M hM h4 τ hτ
  have hχ := w986727 e e' hθ σ
  have w262054 : ‖w667951 M τ‖ ^ r ≤ μ ^ r * ‖w667951 M τ'‖ ^ r := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (w192473 hμ.le e hθ) r
  have w970608 : (μ ^ w277345 g * ‖w593078 M τ'‖) ^ T ≤ ‖w593078 M τ‖ ^ T :=
    pow_le_pow_left₀ (mul_nonneg (pow_pos hμ _).le (norm_nonneg _)) (w428336 hμ e hW) T
  have w819175 : 0 ≤ max C 0 := le_max_right _ _
  have w137697 := (hC τ' hτ' _ (hσ.conj e e' he)).trans
    (mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg (norm_nonneg (w593078 M τ')) T))
  have w685597 : 0 ≤ μ ^ 4 ^ g := (pow_pos hμ _).le
  have w882351 : 0 ≤ μ ^ (w277345 g * T) := (pow_pos hμ _).le
  calc ‖w941579 M τ σ‖ * ‖w667951 M τ‖ ^ r
      ≤ μ ^ 4 ^ g * ‖w941579 M τ' fun s => e (σ (e'.symm s))‖ *
          (μ ^ r * ‖w667951 M τ'‖ ^ r) := by
        rw [hχ]; exact mul_le_mul_of_nonneg_left w262054 (mul_nonneg w685597 (norm_nonneg _))
    _ = μ ^ (w277345 g * T) *
          (‖w941579 M τ' fun s => e (σ (e'.symm s))‖ * ‖w667951 M τ'‖ ^ r) := by
        rw [← hr, pow_add]; ring
    _ ≤ μ ^ (w277345 g * T) * (max C 0 * ‖w593078 M τ'‖ ^ T) :=
        mul_le_mul_of_nonneg_left w137697 w882351
    _ = max C 0 * (μ ^ w277345 g * ‖w593078 M τ'‖) ^ T := by
        rw [pow_mul, mul_pow]; ring
    _ ≤ max C 0 * ‖w593078 M τ‖ ^ T := mul_le_mul_of_nonneg_left w970608 w819175

end w439130.w611278
