import P.M03552

set_option autoImplicit false
noncomputable section
namespace w581521.w209888.w417231
open Matrix Complex Filter Topology Metric w581521.H w581521.Z
open w581521.Z.w856118 (row w469215 w897001 w786441 w044709 w330328 w513605)
open w581521.w964983 (w731612 v376252 w379299)
open w581521.v783488 (w122178)
open w810138.F (v343061)
variable {κ : Type} [Fintype κ] {D : w063846} {c : w122178 D} {θ : w295602 D.n ℝ → κ → ℂ} (hA : ∀ k, AnalyticOnNhd ℂ (fun v => θ (c.pt v) k) c.Ω)
include hA
theorem v537254 (lo : Z.w687506) (hr : w538051) (wr : v783488.w580855) (cn : w731612) {𝒯 : Finset (Finset κ)} {k : ℕ} (b : D.Base 3 θ 𝒯)
    (w357546 : ∀ i, D.w387038 3 k fun y => θ y i) {v₁ : w779472 c.N} (h₁ : v₁ ∈ c.Ω) (a : D.w498032) : ∃ E : ℝ, ∀ t (r : ℝ)
      (ρ : κ → w779472 c.N → κ → ℂ), w379299 D t → t *ᵥ c.pt v₁ ∈ a.set → r ≤ Real.exp (-(E * (1 + ‖t *ᵥ c.pt v₁‖))) →
      (∀ i, ∀ v ∈ c.Ω, ρ i v = v343061 θ i (t *ᵥ c.pt v)) → ∃ (i₀ : κ) (I : Fin c.N → κ), (∀ i, ‖ρ i₀ v₁ i‖ ≤ 1) ∧
        AnalyticOnNhd ℂ (fun v => ρ i₀ v ∘ I) (ball v₁ r) ∧ (∀ v ∈ ball v₁ r, θ (t *ᵥ c.pt v) i₀ ≠ 0 ∧ ‖ρ i₀ v‖ ≤ 3) ∧
          r ≤ ‖(fderiv ℂ (fun v => ρ i₀ v ∘ I) v₁).det‖ := by
  classical
  have x₁ := (c.bij.1 v₁ h₁).1
  obtain ⟨C₁, l₁⟩ := lo D 3 κ _ _ a three_pos w357546 fun y hy => Function.ne_iff.1 (b.model.ne y hy)
  obtain ⟨C₂, l₂⟩ := lo D 3 (Fin (c.N + 1) → κ) _ (fun J y => (of fun j => row c θ y (J j)).det) a three_pos
    (fun J => wr D c 3 k (fun j y => θ y (J j)) fun j => w357546 _) fun y hy => by
      obtain ⟨i, z⟩ := Function.ne_iff.1 (b.model.ne y hy)
      obtain ⟨I, hI⟩ := v783488.w667821 b hA (c₀ := i) (c.bij.2 y hy).1 (by rwa [(c.bij.2 y hy).2.1])
      exact ⟨_, (w469215 hA hy z I).2.trans_ne (mul_ne_zero (pow_ne_zero _ z) (LinearMap.isUnit_det _
        ((LinearMap.isUnit_iff_ker_eq_bot _).2 (LinearMap.ker_eq_bot.2 hI))).ne_zero)⟩
  obtain ⟨B, e, w971503, hB⟩ := w897001 b.w499379
  obtain ⟨δ, δ0, s, K, -, w067778, w821985⟩ := w964983.P.w305471 c h₁
  obtain ⟨R, hR⟩ := w067778.isBounded.exists_norm_le
  obtain ⟨S, hS⟩ := w964983.P.v818318 (D := w964983.P.w744003 x₁)
  obtain ⟨C, n, g, -⟩ := (cn D).2.2.2.2
  obtain ⟨G, w400965, hG⟩ : ∃ G : ℝ, 0 < G ∧ ∀ t, w379299 D t → ∀ v ∈ ball v₁ δ,
      ‖θ (t *ᵥ c.pt v)‖ ≤ G * (1 + ‖t *ᵥ c.pt v₁‖) ^ e := ⟨B * (1 + D.n * (|S| * |R|)) ^ e, by positivity, fun t w425014 v w573381 => by
    rw [mul_assoc, ← mul_pow, add_mul, one_mul]
    refine (hB _ (w425014.2 _ (c.bij.1 v (s w573381)).1)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (add_le_add (w964983.P.v207317 _) ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (w384949.w949409
        (K := |S| * (1 + ‖t *ᵥ c.pt v₁‖)) (fun i j => (hS t w425014.1 i j).1.trans (mul_le_mul_of_nonneg_right
          (le_abs_self S) (by positivity))) _ i).trans ?_)) e) (by positivity))
    rw [mul_assoc (D.n : ℝ), mul_right_comm |S| |R|]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((hR _ (w821985 w573381)).trans (le_abs_self R)) (by positivity))
      (by positivity)⟩
  refine ⟨max (C₁ + e + Fintype.card κ * (4 * G) / δ) (C₂ + (e * (c.N + 1) + n : ℕ) +
    Fintype.card (Fin (c.N + 1) → κ) * (c.N + 1 : ℕ) * B ^ (c.N + 1) * (1 + |C|)), fun t r ρ w425014 m le hρ => ?_⟩
  have w464246 : ∀ i, ∀ v ∈ c.Ω, AnalyticAt ℂ (fun v => θ (t *ᵥ c.pt v) i) v := fun i v w573381 =>
    ((hA i _ (c.bij.2 _ (w425014.2 _ (c.bij.1 v w573381).1)).1).comp (f := fun v => c.cd (t *ᵥ c.pt v)) (hr D c t w425014 v w573381).1).congr
      ((c.op.1.eventually_mem w573381).mono fun v w573381 => congrArg (θ · i) (c.bij.2 _ (w425014.2 _ (c.bij.1 v w573381).1)).2.1)
  have x := w786441 m
  have ne := b.model.ne _ x
  obtain ⟨i₀, -, w382937⟩ := Finset.univ.exists_max_image (fun i => ‖θ (t *ᵥ c.pt v₁) i‖)
    ((Function.ne_iff.1 ne).imp fun _ _ => Finset.mem_univ _)
  have w404413 := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => w382937 i (Finset.mem_univ _)
  have z := norm_pos_iff.1 ((norm_pos_iff.2 ne).trans_le w404413)
  obtain ⟨I, hI⟩ := w044709 (row c θ (t *ᵥ c.pt v₁)) (i₀ := i₀) z fun i => w382937 i (Finset.mem_univ _)
  have mono : ∀ {E E' s : ℝ}, r ≤ Real.exp (-(E * (1 + ‖t *ᵥ c.pt v₁‖))) → E' ≤ E →
      Real.exp (-(E' * (1 + ‖t *ᵥ c.pt v₁‖))) ≤ s → r ≤ s := fun a l b =>
    a.trans ((Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right l (by positivity)))).trans b)
  have r1 : r ≤ ‖θ (t *ᵥ c.pt v₁)‖ * δ / (4 * (G * (1 + ‖t *ᵥ c.pt v₁‖) ^ e)) := mono le (le_max_left _ _)
    (w330328 ((l₁ _ m).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => norm_le_pi_norm (θ (t *ᵥ c.pt v₁)) i).trans_eq (by
      rw [nsmul_eq_mul, Finset.card_univ]; field_simp))) (by positivity) (by positivity) (norm_nonneg _))
  have w456038 := fun v (w573381 : v ∈ ball v₁ r) => w513605 (F := fun v => θ (t *ᵥ c.pt v)) (differentiableOn_pi.2 fun i v w573381 =>
    (w464246 i v (s w573381)).differentiableAt.differentiableWithinAt) (hG t w425014) δ0 w404413 ne ((mem_ball.1 w573381).trans_le r1)
  refine ⟨i₀, I, fun i => ?_, fun v w573381 => ?_, fun v w573381 => ⟨(w456038 v w573381).2.1, (congrArg norm (hρ _ v (s (w456038 v w573381).1))).trans_le (w456038 v w573381).2.2⟩,
    mono le (le_max_right _ _) (w330328 ((l₂ _ m).trans ((Finset.sum_le_card_nsmul _ _ _ fun J _ => hI J).trans ?_))
      (norm_nonneg _) (by positivity) (norm_nonneg _))⟩
  · rw [hρ _ _ h₁]
    exact (norm_div _ _).trans_le (div_le_one_of_le₀ (w382937 i (Finset.mem_univ _)) (norm_nonneg _))
  · have w := s (w456038 v w573381).1
    exact (analyticAt_pi_iff.2 fun p => (w464246 (I p) v w).fun_div (w464246 i₀ v w) (w456038 v w573381).2.1).congr
      ((c.op.1.eventually_mem w).mono fun v w => (congrArg (· ∘ I) (hρ i₀ v w)).symm)
  obtain ⟨d, e1⟩ := w469215 hA x z I
  have e2 : (fderiv ℂ (fun v => ρ i₀ v ∘ I) v₁).det * D.w825404 (t.map ofReal) (c.pt v₁) =
      (fderiv ℂ (fun v p => v343061 θ i₀ (c.pt v) (I p)) (c.cd (t *ᵥ c.pt v₁))).det := by
    rw [((HasFDerivAt.comp (f := fun v => c.cd (t *ᵥ c.pt v)) v₁ d.hasFDerivAt
      (hr D c t w425014 v₁ h₁).1.differentiableAt.hasFDerivAt).congr_of_eventuallyEq (f₁ := fun v => ρ i₀ v ∘ I)
        ((c.op.1.eventually_mem h₁).mono fun v w => congrArg (· ∘ I) ((hρ i₀ v w).trans
          (congrArg _ (c.bij.2 _ (w425014.2 _ (c.bij.1 v w).1)).2.1.symm)))).fderiv]
    exact (congrArg (· * _) (LinearMap.det_comp _ _)).trans ((mul_assoc _ _ _).trans
      ((congrArg _ (hr D c t w425014 v₁ h₁).2).trans (mul_one _)))
  have w694113 := ((cn D).1 _ (w384949.w731153 w425014.1) _ x₁ _ (w384949.w104969 w425014 x₁)).2.2
  rw [show (t.map ofReal).map star = t.map ofReal from Matrix.ext fun _ _ => conj_ofReal _,
    nonsing_inv_mul_cancel_right _ _ (w384949.w731153 w425014.1).1] at w694113
  replace w694113 := w694113.trans_le (g _ x₁).2.1
  rw [e1, ← e2, nsmul_eq_mul, Finset.card_univ, norm_mul, norm_mul, norm_pow]
  have w271445 := norm_nonneg (D.w825404 (t.map ofReal) (c.pt v₁))
  have g1 := (g _ x).2.2.2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C)
    (by positivity)) (g _ x).1.le)
  have t1 := pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm _ i₀).trans (hB _ x)) (c.N + 1)
  have w247127 := w964983.P.v207317 (t *ᵥ c.pt v₁)
  generalize ‖D.w825404 (t.map ofReal) (c.pt v₁)‖ = j at w694113 w271445 ⊢
  generalize 1 + ‖t *ᵥ c.pt v₁‖ = w at g1 t1 w247127 ⊢
  have w630743 : j ≤ (1 + |C|) * w ^ n := by
    have := mul_le_mul_of_nonneg_left w694113 (by positivity : 0 ≤ |C| * w ^ n)
    have := mul_le_mul_of_nonneg_right g1 (sq_nonneg j)
    have := one_le_pow₀ (n := n) w247127
    linarith [sq_nonneg (j - 1)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul t1 (mul_le_mul_of_nonneg_left w630743
    (norm_nonneg _)) (by positivity) (by positivity)) (by positivity)) (by positivity)).trans_eq ?_
  ring

end w581521.w209888.w417231
