import Mathlib
import P.M21610

set_option autoImplicit false
noncomputable section
open Matrix Complex

namespace w810138.w289012
variable {g : ℕ}

theorem w735316 {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (w529675 g M))} (hB : Base g M c 𝒯)
    {T : Finset (w529675 g M)} (hT : T ∈ 𝒯) (γ : w467740 g) : ∃ T' ∈ 𝒯, ∀ σ ∈ w499241 g,
      ‖w344779 M T (v089970 γ.1 σ)‖ ^ 2 = ‖(den γ.1 σ).det‖ ^ (4 ^ g) * ‖w344779 M T' σ‖ ^ 2 := by
  classical
  obtain ⟨π, ζ, hζ, hπ, hs⟩ := hB.mono γ
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · refine ⟨T, hT, fun σ _ => ?_⟩
    have h1 : v089970 γ.1 σ = σ := Subsingleton.elim _ _
    simp [h1, Matrix.det_isEmpty]
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · exfalso
    have hc := hB.card T hT
    have : IsEmpty (w529675 g 0) := ⟨fun f => (f (Sum.inl ⟨0, hg⟩)).elim0⟩
    rw [Finset.eq_empty_of_isEmpty T, Finset.card_empty] at hc
    exact (pow_ne_zero g (by norm_num : (4 : ℕ) ≠ 0)) hc.symm
  obtain ⟨U, hU, rfl⟩ : ∃ U ∈ 𝒯, T = U.map π.toEmbedding := by
    obtain ⟨U, hU, h⟩ := Finset.surj_on_of_inj_on_of_card_le (s := 𝒯) (t := 𝒯)
      (fun U _ => U.map π.toEmbedding) (fun U hU => hπ U hU)
      (fun U₁ U₂ _ _ h => Finset.map_injective _ h) le_rfl T hT
    exact ⟨U, hU, h⟩
  refine ⟨U, hU, fun σ hσ => ?_⟩
  obtain ⟨s, w361782, hsi⟩ := hs σ hσ
  have hN : 8 * M ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hM.ne')
  have hζ1 : ∀ i, ‖ζ i‖ = 1 := fun i => by
    have h := congrArg (‖·‖) (hζ i)
    simp only [norm_pow, norm_one] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN).1 h
  have w344415 : ‖s‖ ^ 2 = ‖(den γ.1 σ).det‖ := by
    have h := congrArg (‖·‖) w361782
    simp only [norm_pow] at h
    have h' : (‖s‖ ^ 2) ^ (8 * M ^ 2) = ‖(den γ.1 σ).det‖ ^ (8 * M ^ 2) := by
      rw [← pow_mul, ← h]; ring_nf
    exact (pow_left_inj₀ (by positivity) (norm_nonneg _) hN).1 h'
  have w613870 : w344779 M (U.map π.toEmbedding) (v089970 γ.1 σ) = ∏ i ∈ U, (s * ζ i * w814753 M σ i) := by
    simp only [w344779, Finset.prod_map, Equiv.coe_toEmbedding, hsi]
  have hcard := hB.card U hU
  rw [w613870, norm_prod]
  simp only [norm_mul, hζ1, mul_one]
  rw [Finset.prod_mul_distrib, Finset.prod_const, hcard, w344779, norm_prod, mul_pow, ← pow_mul,
    mul_comm (4 ^ g) 2, pow_mul, w344415]

theorem w897536 (σ : w300491 g) {B : Matrix (Fin g) (Fin g) ℤ} (hB : B.IsSymm) :
    σ + B.map (Int.cast : ℤ → ℂ) ∈ w499241 g ↔ σ ∈ w499241 g := by
  have w588651 : (σ + B.map (Int.cast : ℤ → ℂ)).map im = σ.map im := by
    ext i j; simp
  have hBs : (B.map (Int.cast : ℤ → ℂ)).IsSymm := hB.map _
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, by rwa [w588651] at h2⟩
    simpa using h1.sub hBs
  · rintro ⟨h1, h2⟩
    exact ⟨h1.add hBs, by rwa [w588651]⟩

theorem v414582 (w115471 : w526792) {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (w529675 g M))} (hB : Base g M c 𝒯)
    (h7 : ∀ γ : w467740 g, ∀ τ ∈ w499241 g,
      ‖w814753 M (v089970 γ.1 τ)‖ ^ 2 = ‖(den γ.1 τ).det‖ * ‖w814753 M τ‖ ^ 2)
    {B : Matrix (Fin g) (Fin g) ℤ} (hBs : B.IsSymm) {T : Finset (w529675 g M)} (hT : T ∈ 𝒯) :
    ∃ T' ∈ 𝒯, ∀ σ ∈ w499241 g, ‖w344779 M T σ‖ = ‖w344779 M T' (σ + B.map (Int.cast : ℤ → ℂ))‖ ∧
      ‖w814753 M σ‖ = ‖w814753 M (σ + B.map (Int.cast : ℤ → ℂ))‖ := by
  obtain ⟨γ, hγ⟩ := (w115471 g).1 (-B) (by simpa using hBs.neg)
  obtain ⟨T', hT', h⟩ := w735316 hB hT γ
  refine ⟨T', hT', fun σ hσ => ?_⟩
  have hσ' : σ + B.map (Int.cast : ℤ → ℂ) ∈ w499241 g := (w897536 σ hBs).2 hσ
  have hact : v089970 γ.1 (σ + B.map (Int.cast : ℤ → ℂ)) = σ := by
    rw [(hγ _).1]
    ext i j
    simp
  have hden : (den γ.1 (σ + B.map (Int.cast : ℤ → ℂ))).det = 1 := by
    rw [(hγ _).2, Matrix.det_one]
  have h1 := h _ hσ'
  have h2 := h7 γ _ hσ'
  rw [hact, hden] at h1 h2
  simp only [norm_one, one_pow, one_mul] at h1 h2
  exact ⟨(pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1,
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2⟩

end w810138.w289012
