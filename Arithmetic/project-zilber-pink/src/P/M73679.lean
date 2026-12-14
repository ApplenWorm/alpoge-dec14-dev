import P.M22400
set_option autoImplicit false
noncomputable section
namespace w581521.w964983.G
open Matrix Complex Filter Topology Metric
open w581521.L
theorem w356599 (hc : Lie.w725101) (coe : Lie.w264051) (aut : N.w781405) (cone : w731612) : w826153 := by
  intro D b x h hP
  obtain ⟨g, N, d, W, g₁, hd, w603770, h1, h2, h3⟩ := v233583 hc coe aut cone D b x h hP
  obtain ⟨C, c, hg, hb⟩ := (cone D).2.2.2.2
  have ho : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have hC : 0 ≤ C := (norm_nonneg _).trans (hg _ ho).2.2.2.2
  obtain ⟨w, hw1, hw⟩ := w754670 (W.map (Int.castRingHom ℝ))
  obtain ⟨a, w350689, ha⟩ := w754670 g₁
  let β : ℝ → ℝ → ℝ := fun u S => Fintype.card (Fin N → Fin D.n) * w *
    (Fintype.card (Fin D.n) * (Fintype.card (Fin D.n) * a * (C * (1 + u))) * (C * S)) ^ Fintype.card (Fin N)
  let Λ : ℝ → ℝ := fun S => C * S ^ c * (Fintype.card (Fin N → Fin D.n) * β ‖D.y₀‖ S * β ‖D.y₀‖ S * d.factorial)
  let Z : ℝ → ℝ := fun S => (1 + S ^ 2 * (C * S ^ c)) * β (C * (S ^ 2 * Λ S)) S
  have k : ∀ {t : ℝ}, 0 ≤ t → v505362 (fun S : ℝ => S) fun _ => t := v505362.const
  have pβ : ∀ f : ℝ → ℝ, v505362 (fun S => S) f → v505362 (fun S => S) fun S => β (f S) S := fun f hf =>
    (k (by positivity)).mul ((((k (Nat.cast_nonneg _)).mul ((k (by positivity)).mul ((k hC).mul hf.v547905))).mul
      ((k hC).mul v505362.v011996)).pow _)
  have w076372 : v505362 (fun S : ℝ => S) fun S => C * S ^ c := (k hC).mul (v505362.v011996.pow c)
  have w491592 : v505362 (fun S => S) Λ := w076372.mul ((((k (Nat.cast_nonneg _)).mul (pβ _ (k (norm_nonneg _)))).mul
    (pβ _ (k (norm_nonneg _)))).mul (k (Nat.cast_nonneg _)))
  have w851574 : v505362 (fun S => S) Z := ((v505362.v011996.pow 2).mul w076372).v547905.mul (pβ _ ((k hC).mul ((v505362.v011996.pow 2).mul w491592)))
  obtain ⟨C₂, c₂, hC₂, w512847⟩ := ((k zero_le_three).mul w851574.v547905).pow (Fintype.card (Fin N → Fin D.n) * Fintype.card (Fin d))
  obtain ⟨_, _, -, w019127⟩ := w851574
  obtain ⟨C₁, c₁, hC₁, hΛ⟩ := w491592
  have main : ∀ y ∈ D.X, ∀ γ, w323984 D.L D.y₀ γ → ∀ S, 1 + ‖y‖ ≤ S → 1 ≤ ‖D.w825404 (g * v930430 D γ) y‖ ^ 2 * Λ S ∧
      (‖D.w825404 (g * v930430 D γ) y‖ ≤ S → w732326 ((W * w687699 (Fin N) γ.1).map (Int.castRingHom ℝ)) (Z S)) := fun y hy γ hγ S hS => by
    obtain ⟨σ, p, k, q, R, hσ, w460362, rk, w039537, hk, hq, hR, e1, e2, w694113⟩ := h3 y hy γ hγ
    have hS1 : 1 ≤ S := le_trans (le_add_of_nonneg_right (norm_nonneg _)) hS
    have w375114 : ∀ m u, w379299 D m → ‖m *ᵥ D.y₀‖ ≤ u → w732326 (W.map (Int.castRingHom ℝ) * w687699 (Fin N) (g₁ * m * q⁻¹)) (β u S) :=
      fun m u w517237 hu => hw.mul ((ha.mul (B := m) fun i j => (hb m w517237 i j).1.trans (by gcongr)).mul (B := q⁻¹)
        fun i j => (hb q w039537 i j).2.trans (by rw [hq]; gcongr)).w687699
    have l1 := w663414 hd _ (fun u v e => w603770 (by
      have := congrArg (· ᵥ* w687699 (Fin N) (w656176 ℂ γ⁻¹)) e
      simp only [Matrix.map_mul, w433610, vecMul_vecMul, Matrix.mul_assoc, ← w557286] at this
      rwa [show γ.1.map (Int.castRingHom ℂ) * w656176 ℂ γ⁻¹ = 1 from (w619373 γ).1, w567117, Matrix.mul_one] at this)) hR
      (w375114 k _ rk (by rw [hk])) e2
    obtain ⟨w223984, -, -, w822701, -⟩ := hg y hy
    obtain ⟨p1, p2, w042049, -⟩ := hg _ (w460362.2 _ ho)
    have hG : 1 ≤ C * S ^ c * v376252 D y := w822701.trans (by gcongr)
    have w736210 : 0 ≤ C * S ^ c := mul_nonneg hC (pow_nonneg (zero_le_one.trans hS1) _)
    have w437587 := (hΛ S hS1).1
    have hj := norm_nonneg (D.w825404 (g * v930430 D γ) y)
    generalize ‖D.w825404 (g * v930430 D γ) y‖ = j at *
    have w079641 : 1 ≤ j ^ 2 * v376252 D (p *ᵥ D.y₀) * Λ S := by
      rw [w694113]
      exact (one_le_mul_of_one_le_of_one_le l1 hG).trans_eq (by simp only [Λ]; ring)
    refine ⟨w079641.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _) p2) w437587), fun w839087 i l => ?_⟩
    have w166225 : σ ^ 2 ≤ S ^ 2 * (C * S ^ c) :=
      calc σ ^ 2 ≤ σ ^ 2 * (C * S ^ c * v376252 D y) := le_mul_of_one_le_right (sq_nonneg _) hG
        _ = j ^ 2 * v376252 D (p *ᵥ D.y₀) * (C * S ^ c) := by rw [w694113]; ring
        _ ≤ S ^ 2 * 1 * (C * S ^ c) :=
          mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ hj w839087 2) p2 p1.le (sq_nonneg _)) w736210
        _ = _ := by rw [mul_one]
    have w285968 : ‖p *ᵥ D.y₀‖ ≤ C * (S ^ 2 * Λ S) :=
      calc _ ≤ ‖p *ᵥ D.y₀‖ * (j ^ 2 * v376252 D (p *ᵥ D.y₀) * Λ S) := le_mul_of_one_le_right (norm_nonneg _) w079641
        _ = ‖p *ᵥ D.y₀‖ * v376252 D (p *ᵥ D.y₀) * (j ^ 2 * Λ S) := by ring
        _ ≤ _ := mul_le_mul w042049 (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hj w839087 2) w437587) (mul_nonneg (sq_nonneg _) w437587) hC
    rw [e1, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hσ]
    exact mul_le_mul (by nlinarith only [sq_nonneg (σ - 1), hσ, w166225]) (w375114 p _ w460362 w285968 i l) (abs_nonneg _)
      (add_nonneg zero_le_one (mul_nonneg (sq_nonneg _) w736210))
  have fin : ∀ S, 1 ≤ S → C₁ * S ^ c₁ ≤ C₁ * C₂ * S ^ (c₁ + c₂) ∧ C₂ * S ^ c₂ ≤ C₁ * C₂ * S ^ (c₁ + c₂) ∧
      1 ≤ C₁ * S ^ c₁ := fun S hS => by
    have a1 := one_le_mul_of_one_le_of_one_le hC₁ (one_le_pow₀ (n := c₁) hS)
    have a2 := one_le_mul_of_one_le_of_one_le hC₂ (one_le_pow₀ (n := c₂) hS)
    rw [pow_add, mul_mul_mul_comm]
    exact ⟨le_mul_of_one_le_right (by linarith) a2, le_mul_of_one_le_left (by linarith) a1, a1⟩
  refine ⟨g, C₁ * C₂, c₁ + c₂, h1, fun y hy => ⟨fun γ hγ => ?_, fun T hT s hs => ?_⟩⟩
  · have hS : 1 ≤ 1 + ‖y‖ := le_add_of_nonneg_right (norm_nonneg _)
    obtain ⟨f1, -, w207706⟩ := fin _ hS
    have l1 := (main y hy γ hγ _ le_rfl).1.trans (mul_le_mul_of_nonneg_left (hΛ _ hS).2 (sq_nonneg _))
    refine le_trans ((one_le_sq_iff₀ (by positivity)).1 (l1.trans ?_)) (mul_le_mul_of_nonneg_right f1 (norm_nonneg _))
    rw [mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ w207706 two_ne_zero) (sq_nonneg _)
  · choose! γ hγ using hs
    have hS0 : 1 ≤ 1 + ‖y‖ := le_add_of_nonneg_right (norm_nonneg _)
    have hS : 1 ≤ (1 + ‖y‖) * T := one_le_mul_of_one_le_of_one_le hS0 hT
    refine ((v728609 s (fun φ => W * w687699 (Fin N) (γ φ).1) (fun φ hφ φ' hφ' e => ?_) (le_add_of_nonneg_right (w019127 _ hS).1)
      fun φ hφ i l => ?_).trans (w512847 _ hS).2).trans (fin _ hS).2.1
    · exact (hγ φ hφ).2.1.trans ((congrArg (fun (F : w295602 D.n ℝ → ℂ) (x : D.X) => F x.1) (h2 (γ φ) (γ φ') e)).trans
        (hγ φ' hφ').2.1.symm)
    · exact ((main y hy _ (hγ φ hφ).1 _ (le_mul_of_one_le_right (by linarith) hT)).2
        ((hγ φ hφ).2.2.trans (le_mul_of_one_le_left (by linarith) hS0)) i l).trans (le_add_of_nonneg_left zero_le_one)

end w581521.w964983.G
