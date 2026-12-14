module
public import P.M53251

@[expose] public section

noncomputable section
namespace w439130.v447140.w851393
open MvPolynomial

variable {p : ℕ} [Fact p.Prime]

private theorem w324784 {w : Fin 2 → ℕ} {δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (hΦ : IsWeightedHomogeneous w Φ δ) : IsWeightedHomogeneous w (w454857 p Φ) δ := by
  intro n hn
  apply hΦ
  intro h0
  apply hn
  simp [w454857, coeff_map, h0]

private theorem w460279 {w : Fin 2 → ℕ} {φ : w669257 p} {δ : ℕ}
    (h : φ.IsWeightedHomogeneous w δ) (i : Fin 2) : (pderiv i φ).IsWeightedHomogeneous w (δ - w i) := by
  intro n hn
  rw [coeff_pderiv] at hn
  have h2 := h (left_ne_zero_of_mul hn)
  rw [map_add, Finsupp.weight_single, one_smul] at h2
  omega

private theorem w877764 {w : Fin 2 → ℕ} {φ : w669257 p} {δ : ℕ} (c : w646443 p)
    (h : φ.IsWeightedHomogeneous w δ) : (C c * φ).IsWeightedHomogeneous w δ := by
  intro n hn
  rw [coeff_C_mul] at hn
  exact h (right_ne_zero_of_mul hn)

private theorem w224781 {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} {l m : ZMod p}
    (hΦ : IsWeightedHomogeneous (w439130.v447140.wt a b) Φ δ) (hab : a = b ∨ l * m = 0) :
    ∃ w : ℕ, (w697402 p l m Φ).IsWeightedHomogeneous (w439130.v447140.wt a b) w := by
  have h0 := w460279 (w324784 (p := p) hΦ) 0
  have h1 := w460279 (w324784 (p := p) hΦ) 1
  have e0 : w439130.v447140.wt a b 0 = a := rfl
  have e1 : w439130.v447140.wt a b 1 = b := rfl
  rw [e0] at h0
  rw [e1] at h1
  rcases hab with rfl | hlm
  · exact ⟨_, (w877764 _ h0).add (w877764 _ h1)⟩
  · rcases mul_eq_zero.1 hlm with rfl | rfl
    · refine ⟨δ - b, ?_⟩
      have : w697402 p 0 m Φ = C (algebraMap (ZMod p) (w646443 p) m) * pderiv 1 (w454857 p Φ) := by simp [w697402]
      rw [this]
      exact w877764 _ h1
    · refine ⟨δ - a, ?_⟩
      have : w697402 p l 0 Φ = C (algebraMap (ZMod p) (w646443 p) l) * pderiv 0 (w454857 p Φ) := by simp [w697402]
      rw [this]
      exact w877764 _ h0

private theorem w995517 (l m : ZMod p) (Φ : MvPolynomial (Fin 2) ℤ) :
    w697402 p l m Φ ^ p = C (algebraMap (ZMod p) (w646443 p) l) * pderiv 0 (w454857 p Φ) ^ p +
      C (algebraMap (ZMod p) (w646443 p) m) * pderiv 1 (w454857 p Φ) ^ p := by
  haveI : CharP (w646443 p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (w646443 p)).injective p
  haveI : CharP (w669257 p) p := charP_of_injective_algebraMap (algebraMap (w646443 p) (w669257 p)).injective p
  rw [w697402, add_pow_char, mul_pow, mul_pow, ← C_pow, ← C_pow, ← map_pow (algebraMap (ZMod p) (w646443 p)),
    ← map_pow (algebraMap (ZMod p) (w646443 p)), ZMod.pow_card, ZMod.pow_card]

theorem w980697 (w112323 : w618295) : w833813 := by
  intro p _ a b δ Φ l m hΦ hrel hab
  haveI : DecompositionMonoid (w669257 p) := by
    first
      | exact inferInstance
      | (letI := UniqueFactorizationMonoid.toGCDMonoid (w669257 p); exact inferInstance)
      | (letI := UniqueFactorizationMonoid.toNormalizedGCDMonoid (w669257 p); exact inferInstance)
  obtain ⟨w, hw⟩ := w224781 (p := p) hΦ hab
  obtain ⟨g, hg⟩ := (w112323 p a b δ Φ).2 hΦ l m
  refine ⟨w697402 p l m Φ ^ p,
    C (algebraMap (ZMod p) (w646443 p) l) * (C (b : w646443 p) * X 1 ^ p * w116538 p Φ) -
      C (algebraMap (ZMod p) (w646443 p) m) * (C (a : w646443 p) * X 0 ^ p * w116538 p Φ), g, p • w, ?_, hw.pow p,
    hrel.pow_left, hg⟩
  rw [w995517, w988498, w603970, w989800]
  simp only [map_add, map_mul, map_sub, map_neg, map_pow]
  ring

end w439130.v447140.w851393
