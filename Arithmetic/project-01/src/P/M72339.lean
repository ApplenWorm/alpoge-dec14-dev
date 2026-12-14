module
public import P.M63948
public import P.M15273
public import P.M24340
public import P.M10065

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

def w967579 {M : ℕ} (σ : w935068 g 2 → w935068 g M) (r : ℕ) (a : w935068 g M) :
    MvPolynomial (w935068 g M) ℚ :=
  (∏ s, MvPolynomial.X (σ s)) * MvPolynomial.X a ^ r

theorem w416626 {M : ℕ} (σ : w935068 g 2 → w935068 g M) (r : ℕ)
    (a : w935068 g M) : (w967579 σ r a).IsHomogeneous (4 ^ g + r) := by
  have w728137 : (∏ s, (MvPolynomial.X (σ s) : MvPolynomial (w935068 g M) ℚ)).IsHomogeneous
      (∑ _s : w935068 g 2, 1) :=
    MvPolynomial.IsHomogeneous.prod _ _ _ fun s _ => MvPolynomial.isHomogeneous_X ℚ (σ s)
  have w462571 := (MvPolynomial.isHomogeneous_X ℚ a).pow r
  rw [Finset.sum_const, Finset.card_univ, w870290, smul_eq_mul, mul_one] at w728137
  rw [one_mul] at w462571
  exact w728137.mul w462571

theorem w109574 {M : ℕ} (σ : w935068 g 2 → w935068 g M) (r : ℕ)
    (a : w935068 g M) (f : w935068 g M → ℂ) :
    MvPolynomial.aeval f (w967579 σ r a) = (∏ s, f (σ s)) * f a ^ r := by
  simp [w967579, map_prod]

theorem w469973 {M T r : ℕ} (hi : w326662 g M) (hM : 0 < M) (h4 : 4 ∣ M) (hT : 0 < T)
    (hr : 4 ^ g + r = w277345 g * T) {C : ℝ}
    (hC : ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
      ∀ σ : w935068 g 2 → w935068 g M, w778806 σ →
        ‖w941579 M τ σ‖ * ‖w667951 M τ‖ ^ r ≤ C * ‖w593078 M τ‖ ^ T) :
    ∃ C' : ℕ → ℝ, w055978 g M ((r : ℝ) / T) C' := by
  classical
  have key : ∀ σ : w935068 g 2 → w935068 g M, ∃ w025914 : ℝ, 0 ≤ w025914 ∧ (w778806 σ →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ → ∀ (L : Type) [Field L] [NumberField L] (φ : L →+* ℂ)
        (x : w935068 g M → L) (w : Frame g M → L) (s t : ℂ), s ≠ 0 → t ≠ 0 → w ≠ 0 →
        (∀ a, s * φ (x a) = MvPolynomial.aeval (w667951 M τ) (w967579 σ r a)) →
        (fun k => t * φ (w k)) = w593078 M τ →
        Height.logHeight x ≤ T * Height.logHeight w + w025914 * Module.finrank ℚ L) := by
    intro σ
    by_cases hσ : w778806 σ
    · have hb : ∀ a : w935068 g M, ∃ (m : ℕ) (Q : ℕ → MvPolynomial (Frame g M) ℚ),
          (∀ j, (Q j).IsHomogeneous (j * T)) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
            MvPolynomial.aeval (w667951 M τ) (w967579 σ r a) ^ m + ∑ j ∈ Finset.range m,
              MvPolynomial.aeval (w593078 M τ) (Q (m - j)) *
                MvPolynomial.aeval (w667951 M τ) (w967579 σ r a) ^ j = 0 := by
        intro a
        refine hi T (w967579 σ r a) (hr ▸ w416626 σ r a) ⟨C, fun τ hτ => ?_⟩
        rw [w109574, norm_mul, norm_pow]
        refine le_trans ?_ (hC τ hτ σ hσ)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ a) r)
          (norm_nonneg _)
      choose m Q hQ heq using hb
      obtain ⟨C₀, hC₀, w268015⟩ := w439130.w056416.w616561 T m Q hQ
      refine ⟨C₀, hC₀, fun _ τ hτ L _ _ φ x w s t hs ht hw hx hW => w268015 L φ x w s t hs ht hw fun a => ?_⟩
      rw [hx a, hW]
      exact heq a τ hτ
    · exact ⟨0, le_rfl, fun h => absurd h hσ⟩
  choose w025914 w455610 w115763 using key
  refine ⟨fun d => (∑ σ, w025914 σ) * d / T, ?_⟩
  intro τ hτ L L' _ _ _ _ _ i y w hy hw
  obtain ⟨σ, hσ, hχ⟩ := w138380 hM h4 hτ
  obtain ⟨κ, hκ⟩ := hy
  obtain ⟨κ', hκ'⟩ := hw
  have hθ : ∀ c, w667951 M τ c = κ * i (algebraMap L L' (y c)) := fun c => by
    rw [hκ]; rfl
  have hχ' : ∀ s, w667951 M τ (σ s) ≠ 0 := fun s =>
    Finset.prod_ne_zero_iff.mp hχ s (Finset.mem_univ s)
  have w546330 : κ ≠ 0 := by
    have h := hχ' default
    rw [hθ] at h
    exact left_ne_zero_of_mul h
  have w029413 : ∀ s, algebraMap L L' (y (σ s)) ≠ 0 := fun s h => hχ' s (by rw [hθ, h, map_zero, mul_zero])
  have hθ₀ : w667951 M τ ≠ 0 := fun h => hχ' default (by rw [h]; rfl)
  have hpos : 0 < ‖w941579 M τ σ‖ * ‖w667951 M τ‖ ^ r :=
    mul_pos (norm_pos_iff.mpr hχ) (pow_pos (norm_pos_iff.mpr hθ₀) r)
  have w783065 : w593078 M τ ≠ 0 := by
    intro h
    have hb := hC τ hτ σ hσ
    rw [h, norm_zero, zero_pow hT.ne', mul_zero] at hb
    linarith
  have w690216 : κ' ≠ 0 := by
    rintro rfl
    exact w783065 (by rw [hκ', zero_smul])
  have hw₀ : w ≠ 0 := by
    rintro rfl
    apply w783065
    rw [hκ']
    ext k
    simp
  set χ : L' := ∏ s, algebraMap L L' (y (σ s)) with w153302
  have hχ₀ : χ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ => w029413 s
  have w268015 := w115763 σ hσ τ hτ L' i (χ • (algebraMap L L' ∘ y) ^ r) w (κ ^ (4 ^ g + r)) κ'
    (pow_ne_zero _ w546330) w690216 hw₀ (fun a => ?_) (by rw [hκ']; rfl)
  · rw [Height.logHeight_smul_eq_logHeight _ hχ₀, Height.logHeight_pow, w439130.w056416.w469177] at w268015
    have hfr : Module.finrank ℚ L * Module.finrank L L' = Module.finrank ℚ L' := Module.finrank_mul_finrank ℚ L L'
    have hn : 0 < Module.finrank L L' := by
      refine Nat.pos_of_ne_zero fun h => ?_
      rw [h, mul_zero] at hfr
      exact (Module.finrank_pos (R := ℚ) (M := L')).ne' hfr.symm
    have w511102 : (Module.finrank ℚ L' : ℝ) = Module.finrank ℚ L * Module.finrank L L' := by
      rw [← hfr]; push_cast; ring
    rw [w511102] at w268015
    have hle : w025914 σ ≤ ∑ σ, w025914 σ := Finset.single_le_sum (fun σ _ => w455610 σ) (Finset.mem_univ σ)
    have hnR : (0 : ℝ) < Module.finrank L L' := by exact_mod_cast hn
    have hTR : (0 : ℝ) < T := by exact_mod_cast hT
    have hd : (0 : ℝ) ≤ Module.finrank ℚ L := Nat.cast_nonneg _
    have hle' : w025914 σ * (Module.finrank ℚ L * Module.finrank L L') ≤
        (∑ σ, w025914 σ) * (Module.finrank ℚ L * Module.finrank L L') :=
      mul_le_mul_of_nonneg_right hle (by positivity)
    have w137697 : (r : ℝ) * (Module.finrank L L' * Height.logHeight y) ≤
        T * Height.logHeight w + (∑ σ, w025914 σ) * (Module.finrank ℚ L * Module.finrank L L') := by linarith
    unfold w274347
    rw [div_mul_eq_mul_div, div_add_div _ _ hnR.ne' hTR.ne', div_le_div_iff₀ hTR (by positivity)]
    nlinarith
  · rw [w109574]
    simp only [hθ, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, w870290,
      Pi.smul_apply, Pi.pow_apply, Function.comp_apply, smul_eq_mul, map_mul, map_pow, map_prod, w153302]
    ring

theorem w546789 (hr : w346751) (hi : w396600) : w473393 := by
  intro g _ ε hε
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈ε⁻¹⌉₊ + 1 := ⟨_, rfl⟩
  obtain ⟨T, w954161⟩ : ∃ T : ℕ, T = 4 ^ g * N := ⟨_, rfl⟩
  have hk : 1 ≤ w277345 g := by unfold w277345; omega
  have w128625 : 0 < N := by omega
  have hT : 0 < T := by rw [w954161]; positivity
  have w144431 : 4 ^ g ≤ w277345 g * T := by
    rw [w954161]
    calc 4 ^ g ≤ 4 ^ g * N := Nat.le_mul_of_pos_right _ w128625
      _ ≤ w277345 g * (4 ^ g * N) := Nat.le_mul_of_pos_left _ hk
  obtain ⟨r, hr'⟩ : ∃ r : ℕ, 4 ^ g + r = w277345 g * T := ⟨_, Nat.add_sub_of_le w144431⟩
  obtain ⟨M₀, w140021⟩ := w525922 hr g T r hr'
  obtain ⟨M₁, hM₁⟩ := hi g
  refine ⟨4 * (M₀ + M₁ + 1), by positivity, fun M hM hdvd => ?_⟩
  have h4 : 4 ∣ M := dvd_trans (dvd_mul_right 4 _) hdvd
  have hle : M₀ ≤ M := by
    have := Nat.le_of_dvd hM hdvd
    omega
  have hle₁ : M₁ ≤ M := by
    have := Nat.le_of_dvd hM hdvd
    omega
  obtain ⟨C, hC⟩ := w140021 M hM hle h4
  obtain ⟨C', hC'⟩ := w469973 (hM₁ M hM hle₁ h4) hM h4 hT hr' hC
  refine ⟨C', fun τ hτ L L' _ _ _ _ _ i y w hy hw => le_trans ?_ (hC' τ hτ L L' i y w hy hw)⟩
  refine mul_le_mul_of_nonneg_right ?_ (Height.logHeight_nonneg y)
  have hrR : (r : ℝ) = w277345 g * T - 4 ^ g := by
    have : ((4 ^ g + r : ℕ) : ℝ) = ((w277345 g * T : ℕ) : ℝ) := by rw [hr']
    push_cast at this
    linarith
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  have hceil : ε⁻¹ ≤ ⌈ε⁻¹⌉₊ := Nat.le_ceil _
  have w751008 : (N : ℝ) = ⌈ε⁻¹⌉₊ + 1 := by rw [hN]; push_cast; ring
  have w127254 : 1 ≤ ε * N := by
    rw [w751008]
    have : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε.ne'
    nlinarith
  have w483015 : (T : ℝ) = 4 ^ g * N := by rw [w954161]; push_cast; ring
  rw [hrR, le_div_iff₀ hTR, w483015]
  have w202164 : (0 : ℝ) < 4 ^ g := by positivity
  nlinarith

end w439130.w611278
