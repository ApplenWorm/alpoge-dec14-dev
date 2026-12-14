module
public import P.M99264
public import P.M13715

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

open w439130.w056416

private theorem w886984 {c C C' : ℝ} {D D' : ℕ} {F : w034115 g}
    (h : ∀ x : w144373 g, w149763 c (w144437 x.1) → ‖F.1 x‖ ≤ C * (1 + ‖x.1 none‖) ^ D)
    (hC : C ≤ C') (hC' : 0 ≤ C') (hD : D ≤ D') :
    ∀ x : w144373 g, w149763 c (w144437 x.1) → ‖F.1 x‖ ≤ C' * (1 + ‖x.1 none‖) ^ D' := by
  intro x hx
  have h1 : (1 : ℝ) ≤ 1 + ‖x.1 none‖ := le_add_of_nonneg_right (norm_nonneg _)
  have hp : (0 : ℝ) ≤ (1 + ‖x.1 none‖) ^ D := by positivity
  calc ‖F.1 x‖ ≤ C * (1 + ‖x.1 none‖) ^ D := h x hx
    _ ≤ C' * (1 + ‖x.1 none‖) ^ D := mul_le_mul_of_nonneg_right hC hp
    _ ≤ C' * (1 + ‖x.1 none‖) ^ D' := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 hD) hC'

private theorem w929693 (r : ℚ) (x : w144373 g) :
    (algebraMap ℚ (w034115 g) r).1 x = (r : ℂ) := by
  have h : algebraMap ℚ (w034115 g) = (algebraMap ℂ (w034115 g)).comp (algebraMap ℚ ℂ) :=
    RingHom.ext_rat _ _
  rw [h]
  rfl

private theorem w196313 (s : Multiset (Fin g)) (M : ℕ) (c : w935068 g M) (x : w144373 g) :
    (w616038 s M c).1 x = w909634 s (w144437 x.1) (fun j => ((c.1 j : ℕ) : ℝ) / M)
      fun j => ((((c.2 j : ℕ) : ℝ) / M : ℝ) : ℂ) := by
  show w970752 s M (w144437 x.1) 0 c = _
  unfold w970752
  congr 1
  funext j
  push_cast
  simp

theorem w696392 {M : ℕ} {F : w034115 g} (hF : F ∈ w070339 g M) {c : ℝ}
    (hc : 0 < c) : ∃ (C : ℝ) (D : ℕ), ∀ x : w144373 g, w149763 c (w144437 x.1) →
      ‖F.1 x‖ ≤ C * (1 + ‖x.1 none‖) ^ D := by
  unfold w070339 at hF
  induction hF using Algebra.adjoin_induction with
  | mem F hF =>
    rcases hF with rfl | rfl | ⟨p, rfl⟩
    · refine ⟨‖w794249 M‖, 0, fun x _ => ?_⟩
      have h : (algebraMap ℂ (w034115 g) (w794249 M)).1 x = w794249 M := rfl
      rw [h, pow_zero, mul_one]
    · refine ⟨1, 1, fun x _ => ?_⟩
      have h : (w969531 g).1 x = x.1 none := rfl
      rw [h, pow_one, one_mul]
      linarith
    · obtain ⟨C, hC⟩ := w173174 p.1 hc
      refine ⟨C, 0, fun x hx => ?_⟩
      rw [w196313, pow_zero, mul_one]
      exact hC _ hx _ _
  | algebraMap r =>
    refine ⟨‖(r : ℂ)‖, 0, fun x _ => ?_⟩
    rw [w929693, pow_zero, mul_one]
  | add F G _ _ hF hG =>
    obtain ⟨C₁, D₁, h₁⟩ := hF
    obtain ⟨C₂, D₂, h₂⟩ := hG
    have h₁' := w886984 h₁ (le_max_left C₁ 0) (le_max_right C₁ 0) (le_max_left D₁ D₂)
    have h₂' := w886984 h₂ (le_max_left C₂ 0) (le_max_right C₂ 0) (le_max_right D₁ D₂)
    refine ⟨max C₁ 0 + max C₂ 0, max D₁ D₂, fun x hx => ?_⟩
    have h : (F + G).1 x = F.1 x + G.1 x := rfl
    rw [h, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h₁' x hx) (h₂' x hx))
  | mul F G _ _ hF hG =>
    obtain ⟨C₁, D₁, h₁⟩ := hF
    obtain ⟨C₂, D₂, h₂⟩ := hG
    refine ⟨C₁ * C₂, D₁ + D₂, fun x hx => ?_⟩
    have h : (F * G).1 x = F.1 x * G.1 x := rfl
    rw [h, norm_mul, pow_add]
    calc ‖F.1 x‖ * ‖G.1 x‖ ≤ (C₁ * (1 + ‖x.1 none‖) ^ D₁) * (C₂ * (1 + ‖x.1 none‖) ^ D₂) :=
          mul_le_mul (h₁ x hx) (h₂ x hx) (norm_nonneg _) ((norm_nonneg _).trans (h₁ x hx))
      _ = C₁ * C₂ * ((1 + ‖x.1 none‖) ^ D₁ * (1 + ‖x.1 none‖) ^ D₂) := by ring

end w439130.w611278
