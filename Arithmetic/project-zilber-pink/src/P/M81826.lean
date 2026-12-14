import Mathlib
import P.M94773
import P.M19542
set_option autoImplicit false

noncomputable section
namespace w810138
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private def w418688 (𝔩 : Lie g) (w : v460876 g ℝ) : Prop := ∀ A ∈ 𝔩, w * toR A = toR A * w

private lemma w418688.w618419 {𝔩 : Lie g} {w : v460876 g ℝ} (hw : w418688 𝔩 w) :
    ∀ Y ∈ w398963 𝔩, w * Y = Y * w := by
  intro Y hY
  induction hY using Submodule.span_induction with
  | mem Y hY =>
    obtain ⟨A, hA, rfl⟩ := hY
    exact hw A hA
  | zero => simp
  | add Y Z _ _ hY w512847 => rw [mul_add, add_mul, hY, w512847]
  | smul c Y _ hY => rw [mul_smul_comm, smul_mul_assoc, hY]

private lemma w418688.add {𝔩 : Lie g} {v w : v460876 g ℝ} (w573381 : w418688 𝔩 v) (hw : w418688 𝔩 w) :
    w418688 𝔩 (v + w) := fun A hA => by rw [add_mul, mul_add, w573381 A hA, hw A hA]

private lemma w418688.v480196 {𝔩 : Lie g} {w : v460876 g ℝ} (hw : w418688 𝔩 w) : w418688 𝔩 (-w) :=
  fun A hA => by rw [neg_mul, mul_neg, hw A hA]

private lemma w418688.smul {𝔩 : Lie g} {w : v460876 g ℝ} (c : ℝ) (hw : w418688 𝔩 w) : w418688 𝔩 (c • w) :=
  fun A hA => by rw [smul_mul_assoc, mul_smul_comm, hw A hA]

private lemma w418688.v095923 {𝔩 : Lie g} {τ : w300491 g} (hN : w496948 𝔩 τ) {w : v460876 g ℝ} (hw : w418688 𝔩 w) :
    w418688 𝔩 (w040329 τ * w - w * w040329 τ) := by
  intro A hA
  have h := hw.w618419 _ (hN.2.2 A hA)
  have hA' := hw A hA
  calc (w040329 τ * w - w * w040329 τ) * toR A
      = w040329 τ * (w * toR A) - w * (w040329 τ * toR A - toR A * w040329 τ) - w * toR A * w040329 τ := by
        simp only [mul_sub, sub_mul, mul_assoc]; abel
    _ = toR A * (w040329 τ * w - w * w040329 τ) := by
        rw [h, hA']; simp only [mul_sub, sub_mul, mul_assoc]; abel

private lemma w454808 : toR (J (Fin g) ℚ) = J (Fin g) ℝ := by
  ext (i | i) (j | j) <;> simp [toR, Matrix.J, Matrix.one_apply, apply_ite]

private lemma w442939 {A : v460876 g ℚ} (hA : w238469 A) :
    J (Fin g) ℝ * toR A = -((toR A)ᵀ * J (Fin g) ℝ) := by
  have e : ∀ M : v460876 g ℚ, (Rat.castHom ℝ).mapMatrix M = toR M := fun _ => rfl
  have w368920 : toR Aᵀ = (toR A)ᵀ := rfl
  have h := congrArg (Rat.castHom ℝ).mapMatrix hA
  rw [map_add, map_mul, map_mul, map_zero] at h
  simp only [e, w454808, w368920] at h
  exact eq_neg_of_add_eq_zero_right h

private lemma w773120 {A : v460876 g ℚ} (hA : w238469 A) :
    toR A * J (Fin g) ℝ = -(J (Fin g) ℝ * (toR A)ᵀ) := by
  have h2 := w442939 hA
  have w513829 := J_squared (Fin g) ℝ
  calc toR A * J (Fin g) ℝ = -(J (Fin g) ℝ * J (Fin g) ℝ) * toR A * J (Fin g) ℝ := by
        rw [w513829, neg_neg, one_mul]
    _ = -(J (Fin g) ℝ * (J (Fin g) ℝ * toR A) * J (Fin g) ℝ) := by
        simp only [neg_mul, mul_assoc]
    _ = -(J (Fin g) ℝ * (toR A)ᵀ) := by
        rw [h2]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc, w513829, mul_one]

private lemma w418688.v179057 {𝔩 : Lie g} (w217862 : w522554 𝔩) {z : v460876 g ℝ} (hz : w418688 𝔩 z) :
    w418688 𝔩 (J (Fin g) ℝ * zᵀ * J (Fin g) ℝ) := by
  intro A hA
  have ha := w773120 (w217862 A hA)
  have hT : (toR A)ᵀ * zᵀ = zᵀ * (toR A)ᵀ := by
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, hz A hA]
  have hb := w442939 (w217862 A hA)
  calc J (Fin g) ℝ * zᵀ * J (Fin g) ℝ * toR A
      = -(J (Fin g) ℝ * ((toR A)ᵀ * zᵀ) * J (Fin g) ℝ) := by
        rw [hT]; simp only [mul_assoc, hb, mul_neg]
    _ = toR A * (J (Fin g) ℝ * zᵀ * J (Fin g) ℝ) := by
        rw [← mul_assoc (J (Fin g) ℝ) (toR A)ᵀ, ← neg_neg (J (Fin g) ℝ * (toR A)ᵀ), ← ha]
        simp only [mul_assoc, neg_mul, neg_neg]

private lemma w209318 {τ : w300491 g} (hτ : τ ∈ w499241 g) (z : v460876 g ℝ) :
    (w814766 τ)⁻¹ * zᵀ * w814766 τ = w040329 τ * (J (Fin g) ℝ * zᵀ * J (Fin g) ℝ) * w040329 τ := by
  have hc := ((w550940 g).1 τ hτ).1
  have hω := J_squared (Fin g) ℝ
  have hinv : (w814766 τ)⁻¹ = -(w040329 τ * J (Fin g) ℝ) := by
    apply Matrix.inv_eq_left_inv
    calc -(w040329 τ * J (Fin g) ℝ) * w814766 τ = w040329 τ * (J (Fin g) ℝ * J (Fin g) ℝ) * w040329 τ := by
          simp only [w814766, neg_mul, mul_neg, neg_neg, mul_assoc]
      _ = 1 := by rw [hω, mul_neg_one, neg_mul, hc, neg_neg]
  rw [hinv]
  simp only [w814766, neg_mul, mul_neg, neg_neg, mul_assoc]

private lemma w158560 {J u : v460876 g ℝ} (w513829 : J * J = -1) :
    J * u * J = (1 / 2 : ℝ) • (-(2 : ℝ) • u - (J * (J * u - u * J) - (J * u - u * J) * J)) := by
  have h1 : J * (J * u) = -u := by rw [← mul_assoc, w513829, neg_one_mul]
  have h2 : u * J * J = -u := by rw [mul_assoc, w513829, mul_neg_one]
  rw [mul_sub, sub_mul, h1, h2]
  simp only [mul_assoc]
  module

theorem w223266 : w983214 := by
  intro g 𝔩 τ₀ z hN hz
  have hu : w418688 𝔩 (J (Fin g) ℝ * zᵀ * J (Fin g) ℝ) := w418688.v179057 hN.2.1 hz
  set u := J (Fin g) ℝ * zᵀ * J (Fin g) ℝ
  have hJ₀ := ((w550940 g).1 τ₀ hN.1).1
  have hD : w418688 𝔩 (w040329 τ₀ * u - u * w040329 τ₀) := hu.v095923 hN
  have w065424 := hD.v095923 hN
  refine ⟨fun A hA => ?_, fun τ hτ => ?_⟩
  · rw [w209318 hN.1, w158560 hJ₀]
    have h := ((hu.smul (-(2 : ℝ))).add w065424.v480196).smul (1 / 2 : ℝ)
    rw [← sub_eq_add_neg] at h
    exact h A hA
  · obtain ⟨w925897, hL⟩ := hτ
    have w513829 := ((w550940 g).1 τ w925897).1
    have w535100 : ∀ w, w418688 𝔩 w → w040329 τ * w - w * w040329 τ = w040329 τ₀ * w - w * w040329 τ₀ := by
      intro w hw
      have := hw.w618419 _ hL
      rw [mul_sub, sub_mul] at this
      rw [← sub_eq_zero]
      calc w040329 τ * w - w * w040329 τ - (w040329 τ₀ * w - w * w040329 τ₀)
          = -(w * w040329 τ - w * w040329 τ₀ - (w040329 τ * w - w040329 τ₀ * w)) := by abel
        _ = 0 := by rw [this, sub_self, neg_zero]
    rw [w209318 w925897, w209318 hN.1, w158560 w513829, w158560 hJ₀, w535100 u hu, w535100 _ hD]

end w810138
