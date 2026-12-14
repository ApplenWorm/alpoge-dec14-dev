import P.M15016
import P.M94276
import P.M23370
import P.M06464

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w209888.w417231
open Matrix Filter Metric w581521.L w581521.H
open w581521.v783488 (w122178)
variable {D : w063846} {κ : Type} [Fintype κ] {θ : w295602 D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)}

open Polynomial in
theorem w008820 (w038768 : w149537) (w222901 : w112019) (w457948 : v783488.v824674) (cn : w964983.w731612) (lo : Z.w687506) (w526082 : w790329) (w777923 : w220970) (c : w122178 D)
    (b : D.Base 3 θ 𝒯) : ∃ k : ℕ, ∀ P (c₀ : ℝ), 0 < c₀ → ∀ᶠ k₁ : ℕ in atTop, ∀ y V (B : ℕ) (X : ℝ), D.v035323 P c₀ y → D.w496948 V y → D.v699124 V B →
      2 ≤ X → B ≤ X → Real.exp (-X) ≤ w987572 D θ 𝒯 y → ∃ Y : ℕ, Y ≤ X ^ k₁ ∧ w417231 θ V y (D.w457948 V y) (Real.exp (X ^ k₁) ^ k) Y := by
  obtain ⟨k, st⟩ := w190154 c
  obtain ⟨c₁, c₂, w144888⟩ := w265778 (D := D) w777923
  obtain ⟨w, -, hw⟩ := b.full
  have w357546 : ∀ i, D.w387038 3 (w * 1) fun y => θ y i := fun i =>
    (hw 1 _).2 ⟨MvPolynomial.X i, MvPolynomial.isHomogeneous_X ℂ i, fun y _ => (MvPolynomial.eval_X i).symm⟩
  obtain ⟨-, -, -, -, w499379⟩ := w457948 D c
  obtain ⟨m1, w066881, -⟩ := c.bij.2 _ (w964983.P.w350410 (D := D))
  refine ⟨k, fun P c₀ c0 => ?_⟩
  obtain ⟨𝒞, fin, w511153⟩ := w038768 D P c₀ c0
  obtain ⟨A, hA⟩ := w222901 D P c₀ c0
  obtain ⟨K, hK⟩ := exists_nat_ge A
  refine ((eventually_all_finite fin (p := fun a (k₁ : ℕ) => ∀ y V (B : ℕ) (X : ℝ), y ∈ a.set → D.v035323 P c₀ y → D.w496948 V y → D.v699124 V B →
    2 ≤ X → B ≤ X → Real.exp (-X) ≤ w987572 D θ 𝒯 y → ∃ Y : ℕ, Y ≤ X ^ k₁ ∧ w417231 θ V y (D.w457948 V y) (Real.exp (X ^ k₁) ^ k) Y)).2
      fun a _ => ?_).mono fun k₁ h y V B X r => let ⟨a, ha, m⟩ := w511153 y r; h a ha y V B X m r
  obtain ⟨E₀, co⟩ := v537254 (fun i => (w499379 _).1 (b.w499379 i).1) lo Z.w384949.w628987 (v783488.w505966.w325679 w764984 w926741 w457948) cn b w357546 m1 a
  obtain ⟨C₂, C0, w079641⟩ := w526082 D κ θ 𝒯 b a
  obtain ⟨e, he⟩ := w240538 (((C (K : ℝ) * X ^ 2 + 3) ^ c₁ + 2) ^ c₂ + (C (K : ℝ) * X ^ 2 + 3) ^ c₁ + (1 + C |E₀|) * (1 + (X + C C₂) * C C₂))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at he
  filter_upwards [eventually_ge_atTop e] with k₁ hk y V B X m r o d w468464 w554734 dp
  replace he := (he X w468464).trans (pow_le_pow_right₀ (by linarith) hk)
  generalize X ^ k₁ = Z at he ⊢
  obtain ⟨v, v1, v2⟩ := hA V y B r o d
  obtain ⟨n, t, t1, t2, w823203, w748634⟩ := w144888 V y (K * B ^ 2) o (w100812 o d.1 (fun i j => by
    exact_mod_cast (v1 i j).trans (mul_le_mul_of_nonneg_right hK (by positivity))) v2)
  have s1 : (((K * B ^ 2 + 3) ^ c₁ : ℕ) : ℝ) ≤ (K * X ^ 2 + 3) ^ c₁ := by push_cast; gcongr
  have s2 : ((((K * B ^ 2 + 3) ^ c₁ + 2) ^ c₂ : ℕ) : ℝ) ≤ ((K * X ^ 2 + 3) ^ c₁ + 2) ^ c₂ := by push_cast; gcongr
  generalize (K * B ^ 2 + 3) ^ c₁ = B₂ at s1 s2 t2
  generalize (B₂ + 2) ^ c₂ = Y at s2 t2
  have w624511 : ‖y‖ ≤ (X + C₂) * C₂ := by
    have a1 := (dp.trans (w079641 y m).2).trans (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp C₂] : C₂ ≤ Real.exp C₂)
      (Real.exp_pos _).le)
    rw [← Real.exp_add, Real.exp_le_exp] at a1
    rw [← div_le_iff₀ C0]
    linarith
  have w886459 := mul_le_mul (le_abs_self E₀) (add_le_add le_rfl w624511 : 1 + ‖y‖ ≤ _) (by positivity) (abs_nonneg E₀)
  have w407511 : 0 ≤ |E₀| * (1 + (X + C₂) * C₂) := by positivity
  have w215507 := norm_nonneg y
  have w550863 : (0 : ℝ) ≤ B₂ := B₂.cast_nonneg
  have w228407 : (0 : ℝ) ≤ Y := Y.cast_nonneg
  have w092168 := Real.add_one_le_exp Z
  rw [add_mul 1, one_mul] at he
  refine ⟨Y, by linarith, st κ θ V y _ Y n t (by linarith) o (by linarith) (by linarith) t1 (fun l => ⟨(t2 l).1, fun i =>
    le_trans (by exact_mod_cast (t2 l).2.1 i) (by linarith : (B₂ : ℝ) ≤ _), (t2 l).2.2⟩) w823203 w748634 fun g w425014 hg => ?_⟩
  rw [← w066881] at hg
  obtain ⟨i₀, I, -, q⟩ := co g (Real.exp Z)⁻¹ (fun i v => w810138.F.v343061 θ i (g *ᵥ c.pt v)) w425014 (by rwa [hg]) (by
    rw [hg, ← Real.exp_neg]; exact Real.exp_le_exp.2 (by linarith)) fun _ _ _ => rfl
  exact ⟨i₀, I, q⟩

end w581521.w209888.w417231
