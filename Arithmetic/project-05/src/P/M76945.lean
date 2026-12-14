module
public import P.M98144

@[expose] public section

noncomputable section
namespace w387988.w607049
open Module MvPolynomial

variable {k : Type} [Field k] [NumberField k] {r : ℕ} {w316707 : Type}
  {ρ : w316707 → MvPolynomial (Fin (r + 1)) k} {ω : w352902 ρ} {Z : v963597 k r}

namespace v963597

private theorem w705692 {I₀ : Fin Z.n → Fin ω.g}
    (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.v489398 ω (I₀ i) (δ p) = if i = p then 1 else 0) (X : Derivation ℚ Z.K Z.K)
    (y : Z.K) : X y = ∑ p, Z.v489398 ω (I₀ p) X * δ p y := by
  simpa using congrArg (fun D : Derivation ℚ Z.K Z.K => D y) (w897006 δ hδ X)

private theorem w322277 {I₀ : Fin Z.n → Fin ω.g}
    (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.v489398 ω (I₀ i) (δ p) = if i = p then 1 else 0) (a : Fin ω.g)
    (X : Derivation ℚ Z.K Z.K) :
    Z.v489398 ω a X = ∑ p, Z.v489398 ω (I₀ p) X * Z.v489398 ω a (δ p) := by
  have h := congrArg (Z.w099395 ω a) (w897006 δ hδ X)
  rw [map_sum] at h
  simpa only [map_smul, smul_eq_mul, w874749] using h

theorem w189636 {deg : w316707 → ℕ} (w178376 : ∀ i, (ρ i).IsHomogeneous (deg i))
    (hω : ω.v556251) (w064593 : ∀ i, aeval Z.ξ (ρ i) = 0) {I₀ : Fin Z.n → Fin ω.g}
    (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.v489398 ω (I₀ i) (δ p) = if i = p then 1 else 0) {m : ℕ}
    (e : Fin m → Fin Z.n → Z.K) (σ : Fin m → Fin Z.n)
    (w477261 : ∀ u : Fin Z.n → Z.K, (∀ a q, ∑ p, u p * δ p (Z.v489398 ω a (δ q)) = 0) →
      u = ∑ s, u (σ s) • e s)
    (w225853 : ∀ u : Fin Z.n → Z.K, (∀ a q, ∑ p, u p * δ p (Z.v489398 ω a (δ q)) = 0) →
      ∀ s p, ∑ l, u l * δ l (e s p) = 0)
    (P : Fin m → Fin ω.g) (V : Fin m → Derivation ℚ Z.K Z.K)
    (hV : ∀ j a q, V j (Z.v489398 ω a (δ q)) = 0)
    (w161318 : ∀ i j, Z.v489398 ω (P i) (V j) = if i = j then 1 else 0) :
    (∀ i j, ⁅V i, V j⁆ = 0) ∧ ∀ i j a, V i (Z.v489398 ω a (V j)) = 0 := by
  have hu : ∀ j a q, ∑ p, Z.v489398 ω (I₀ p) (V j) * δ p (Z.v489398 ω a (δ q)) = 0 := fun j a q => by
    rw [← w705692 δ hδ, hV]
  obtain ⟨γ, hγ⟩ : ∃ γ : Matrix (Fin m) (Fin m) Z.K, ∀ s j, γ s j = Z.v489398 ω (I₀ (σ s)) (V j) :=
    ⟨Matrix.of fun s j => Z.v489398 ω (I₀ (σ s)) (V j), fun _ _ => rfl⟩
  obtain ⟨H, hH⟩ :
      ∃ H : Matrix (Fin m) (Fin m) Z.K, ∀ i s, H i s = ∑ p, e s p * Z.v489398 ω (P i) (δ p) :=
    ⟨Matrix.of fun i s => ∑ p, e s p * Z.v489398 ω (P i) (δ p), fun _ _ => rfl⟩
  have w096801 : ∀ j p, Z.v489398 ω (I₀ p) (V j) = ∑ s, γ s j * e s p := fun j p => by
    have h := congrFun (w477261 _ (hu j)) p
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    simpa only [hγ] using h
  have w487339 : H * γ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, ← w161318 i j, w322277 δ hδ (P i) (V j)]
    simp only [hH, w096801, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have w790689 : ∀ c s p, V c (e s p) = 0 := fun c s p => by
    rw [w705692 δ hδ]
    exact w225853 _ (hu c) s p
  have w674590 : ∀ c i s, V c (H i s) = 0 := fun c i s => by
    simp [hH, Derivation.leibniz, w790689, hV]
  have w411342 : ∀ c s j, V c (γ s j) = 0 :=
    fun c s j => w046384 (V c) (mul_eq_one_comm.mp w487339) (w674590 c) s j
  have w622191 : ∀ i j a, V i (Z.v489398 ω a (V j)) = 0 := fun i j a => by
    rw [w322277 δ hδ a (V j)]
    simp [w096801, Finset.sum_mul, Derivation.leibniz, w411342, w790689, hV]
  refine ⟨fun i j => ?_, w622191⟩
  rw [w897006 δ hδ ⁅V i, V j⁆]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [← (w655028 k r w316707 ρ deg w178376 ω Z w064593).2.2 hω (I₀ p) (V i) (V j), w622191, w622191,
    sub_zero, zero_smul]

end v963597

end w387988.w607049
