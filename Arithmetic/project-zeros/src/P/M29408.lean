module

public import P.M22113
public import P.M85646

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.v468098.v811615

theorem w571092 {w : w883580.w178017} {sc : w816080} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U U' zc : ℝ} (w492985 : U' ≤ U)
    (hS : w332475 w sc h η m k₀ k₁ lo U zc) : w332475 w sc h η m k₀ k₁ lo U' zc := by
  intro P hP
  obtain ⟨h1, h2⟩ := hS P hP
  exact ⟨fun Q _ a b => h1 Q a (b.trans w492985), fun q _ a b => h2 q a (b.trans w492985)⟩

theorem w274528 : ∃ c : ℕ, ∀ {w : w883580.w178017} {sc : w816080} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → w189047} {D R o ε S S₁ w480636 : ℝ} (e j h₀ : ℕ),
    w648824.w841544 sc → sc.e ≤ (sc.T ^ c)⁻¹ → w332475 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).v364617 m k₀ k₁) → 0 < h → 0 < η → k₀ ≤ k₁ →
    zc ≤ Real.log ((2 ^ (e - 2 * j * h₀) : ℕ) : ℝ) → e * Real.log 2 ≤ z → 1 ≤ z →
    2 ^ (h₀ + 1) * (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → v477383.w142918 S S₁ w480636 →
    2 ^ (h₀ + 1) * (Fintype.card σ : ℝ) * z ≤ S₁ →
    2 ^ h₀ * (10 ^ 5 * (Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ + 1)) ≤ S₁ →
    10 ^ 12 * (S₁ ^ 6 * Real.log S) ≤ S → 2 ^ h₀ * R ≤ S₁ / 16 →
    2 ^ h₀ * (D + 50 * S₁ ^ 6 * Real.log S) ≤ S / 10 ^ 11 →
    e * Real.log 2 + (30 * h₀ + 60) * Real.log sc.T ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) →
    lo + (c + 30) * Real.log sc.T ≤ U - (30 * h₀ + 5) * Real.log sc.T → zc ≤ lo → 1 ≤ Fintype.card σ → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    2 ^ h₀ * (R + 5000 * Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ + w480636) ≤ S₁ / 8 →
    sc.T ^ 10 ≤ (2 : ℝ) ^ j → (2 : ℝ) ^ j ≤ 2 * sc.T ^ 10 → 2 * j * h₀ ≤ e →
    ∀ s : v568754 w sc h η P (fun _ => 2 ^ e) D R o ε,
      ∃ s' : v568754 w sc h η (w079898 h₀ P) (fun _ => 2 ^ (e - 2 * j * h₀)) (2 ^ h₀ * (D + 50 * S₁ ^ 6 * Real.log S))
          (2 ^ h₀ * (R + 5000 * Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ + w480636))
          (2 ^ h₀ * (o + 70 * w480636))
          (2 ^ h₀ * (ε + 4 * o₁ sc) + Real.sqrt (m * ((k₁ - k₀ : ℤ) * η) / 2 ^ h₀) + o₁ sc),
        ∀ δ : ℝ, w648824.w974681 sc (w858600 h η P) s.y lo U δ →
          w648824.w974681 sc (w858600 h η (w079898 h₀ P)) s'.y lo (U - (30 * h₀ + 5) * Real.log sc.T)
            (2 ^ (h₀ + 1) * (δ + 4 * o₁ sc) + w648824.w729643 sc) := by
  obtain ⟨c₁, hI⟩ := w686462
  obtain ⟨c₂, w528665⟩ := w710468
  refine ⟨max c₁ c₂, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P D R o ε S S₁ w480636 e j h₀ hT he hS hP hh hη hk w100591 w134867 w922698 w251034 w181890
    w234599 hsq w214926 hR hD hU hUT hlo w147078 hcard w505168 w999325 hj1 hj2 w937123 s
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have w462571 : ∀ c' ≤ max c₁ c₂, sc.e ≤ (sc.T ^ c')⁻¹ := fun c' hc' =>
    he.trans (inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ w857782 hc'))
  have w154330 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
  have w017120 : 0 ≤ (h₀ : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) w154330
  have w203211 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hm1 : (c₁ : ℝ) ≤ ((max c₁ c₂ : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
  have w304552 : (c₂ : ℝ) ≤ ((max c₁ c₂ : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
  have w206306 : lo + (c₁ + 30) * Real.log sc.T ≤ U - 30 * h₀ * Real.log sc.T := by
    linarith [mul_le_mul_of_nonneg_right hm1 w154330]
  have w384177 : lo + (c₂ + 30) * Real.log sc.T ≤ U - 30 * h₀ * Real.log sc.T := by
    linarith [mul_le_mul_of_nonneg_right w304552 w154330]
  have hcz : 0 ≤ (Fintype.card σ : ℝ) * z := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have w142431 : Real.log ((2 ^ (e - 2 * j * h₀) : ℕ) : ℝ) = ((e - 2 * j * h₀ : ℕ) : ℝ) * Real.log 2 := by
    rw [Nat.cast_pow, Real.log_pow]; push_cast; ring
  have w221290 : ((e - 2 * j * h₀ : ℕ) : ℝ) ≤ e := by exact_mod_cast Nat.sub_le e (2 * j * h₀)
  have hlq : Real.log ((2 ^ (e - 2 * j * h₀) : ℕ) : ℝ) ≤ e * Real.log 2 := by
    rw [w142431]; exact mul_le_mul_of_nonneg_right w221290 w203211
  obtain ⟨s₁, hA₁⟩ := hI e j h₀ hT (w462571 c₁ (le_max_left _ _)) hS hP w100591 w134867 w922698 w251034 w181890 w234599 hsq w214926 hR hD
    (by linarith) w206306 w147078 hcard w505168 w999325 hj1 hj2 w937123 s
  have h2p : (0 : ℝ) < 2 ^ h₀ := by positivity
  have w400025 : (2 : ℝ) ^ h₀ ≤ 2 ^ (h₀ + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)
  have w565491 : 2 ^ h₀ * (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [mul_assoc] at w251034 ⊢; exact (mul_le_mul_of_nonneg_right w400025 hcz).trans w251034
  have w338353 : 2 ^ h₀ * (Fintype.card σ : ℝ) * z ≤ S₁ := by
    rw [mul_assoc] at w234599 ⊢; exact (mul_le_mul_of_nonneg_right w400025 hcz).trans w234599
  have hS₁ : (10 : ℝ) ^ 9 ≤ S₁ := w181890.w890057
  have hδr : w480636 ≤ 1 := w181890.w922889
  have w840191 : 0 ≤ Real.log S₁ := Real.log_nonneg (by linarith)
  have w494859 : 0 ≤ Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ :=
    mul_nonneg (Real.sqrt_nonneg _) w840191
  have hRh : 2 ^ h₀ * (R + 5000 * Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ + w480636) ≤ S₁ / 2 := by
    linarith
  have w706330 : 2 ^ h₀ * (D + 50 * S₁ ^ 6 * Real.log S) ≤ S / 10 ^ 10 := by
    have : (0 : ℝ) ≤ S := by linarith [w181890.w414919]
    linarith
  have hSup := w571092 (show U - 30 * h₀ * Real.log sc.T + 30 * Real.log sc.T ≤ U + 30 * Real.log sc.T by
    have : (0 : ℝ) ≤ 30 * h₀ * Real.log sc.T := by positivity
    linarith) hS
  obtain ⟨s₂, -, hA₂⟩ := w528665 (q := fun _ => 2 ^ (e - 2 * j * h₀)) (U := U - 30 * h₀ * Real.log sc.T) hT
    (w462571 c₂ (le_max_right _ _)) hSup hP hh hη hk (fun _ => w100591) (fun _ => hlq.trans w134867) w922698 w565491 w181890 hRh w338353
    w706330 (fun _ => by nlinarith) w384177 w147078 hcard (by linarith) (by nlinarith) s₁
  refine ⟨s₂, fun δ hδ => ?_⟩
  have key := hA₂ _ (hA₁ δ hδ)
  have e1 : U - 30 * h₀ * Real.log sc.T - 5 * Real.log sc.T = U - (30 * h₀ + 5) * Real.log sc.T := by ring
  have e2 : 2 * (2 ^ h₀ * (δ + 4 * o₁ sc)) + w648824.w729643 sc = 2 ^ (h₀ + 1) * (δ + 4 * o₁ sc) + w648824.w729643 sc := by
    ring
  rw [e1, e2] at key
  exact key

end w920300.v468098
