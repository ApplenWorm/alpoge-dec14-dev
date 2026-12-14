import P.M41531
import P.M16563

noncomputable section

open MvPolynomial

namespace w439130.w772194.w967689

open w439130.w772194

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ] {n : ℕ}
  {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k} {ι : Type}
  {s : ι → K} {S : ι → Polynomial (MvPolynomial (Fin n) k)}

def w197712 (Δ : MvPolynomial (Fin n) k) (S : ι → Polynomial (MvPolynomial (Fin n) k)) (p :
    v506607 n × ℂ) :
    ι → ℂ :=
  fun i => w765188 p (S i) / w765188 p (Polynomial.C Δ)

theorem w374898 (hS : ∀ i, w492717 ξ t (S i) = aeval ξ Δ * s i) (G : MvPolynomial ι k) :
    ∃ (d : ℕ) (P : Polynomial (MvPolynomial (Fin n) k)), w492717 ξ t P = aeval ξ Δ ^ d * aeval s G ∧
      ∀ p : v506607 n × ℂ, w765188 p (Polynomial.C Δ) ≠ 0 →
        w765188 p P = w765188 p (Polynomial.C Δ) ^ d * aeval (w197712 Δ S p) G := by
  induction G using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, Polynomial.C (C a), ?_, fun p _ => ?_⟩
    · simp [w492717]
    · simp [w765188]
  | add G H hG hH =>
    obtain ⟨d, P, hP, hP'⟩ := hG
    obtain ⟨e, Q, hQ, hQ'⟩ := hH
    refine ⟨d + e, Polynomial.C Δ ^ e * P + Polynomial.C Δ ^ d * Q, ?_, fun p hp => ?_⟩
    · rw [← w916771] at hP hQ ⊢
      simp only [map_add, map_mul, map_pow, hP, hQ, w916771, w293528]
      ring
    · simp only [map_add, map_mul, map_pow, hP' p hp, hQ' p hp]
      ring
  | mul_X G i hG =>
    obtain ⟨d, P, hP, hP'⟩ := hG
    refine ⟨d + 1, P * S i, ?_, fun p hp => ?_⟩
    · rw [← w916771] at hP ⊢
      rw [map_mul, hP, w916771, hS, map_mul, aeval_X]
      ring
    · have h : w765188 p (S i) = w765188 p (Polynomial.C Δ) * w197712 Δ S p i := by
        simp only [w197712, mul_div_cancel₀ _ hp]
      rw [map_mul, hP' p hp, map_mul, aeval_X, h]
      ring

theorem w807215 (hS : ∀ i, w492717 ξ t (S i) = aeval ξ Δ * s i) (G : MvPolynomial ι k) :
    ∃ d : ℕ, ∀ d' ≥ d, ∃ P : Polynomial (MvPolynomial (Fin n) k), w492717 ξ t P = aeval ξ Δ ^ d'
        * aeval s G ∧
      ∀ p : v506607 n × ℂ, w765188 p (Polynomial.C Δ) ≠ 0 →
        w765188 p P = w765188 p (Polynomial.C Δ) ^ d' * aeval (w197712 Δ S p) G := by
  obtain ⟨d, P, hP, hP'⟩ := w374898 hS G
  refine ⟨d, fun d' hd => ⟨Polynomial.C Δ ^ (d' - d) * P, ?_, fun p hp => ?_⟩⟩
  · rw [← w916771] at hP ⊢
    rw [map_mul, map_pow, hP, w916771, w293528, ← mul_assoc, ← pow_add,
        Nat.sub_add_cancel hd]
  · rw [map_mul, map_pow, hP' p hp, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hd]

theorem w741837 {Z : v748001 n} (w512847 : w744866 ξ t Δ Z) {p : v506607 n × ℂ} (hp : p ∈
    Z.w715738) :
    w765188 p (Polynomial.C Δ) ≠ 0 := by
  rw [w512847.w937512]
  exact hp.2

theorem w062837 {Z : v748001 n} (w512847 : w744866 ξ t Δ Z)
    (hS : ∀ i, w492717 ξ t (S i) = aeval ξ Δ * s i) {G : MvPolynomial ι k} (hG : aeval s G = 0)
    {p : v506607 n × ℂ} (hp : p ∈ Z.w715738) : aeval (w197712 Δ S p) G = 0 := by
  obtain ⟨d, P, hP, hP'⟩ := w374898 hS G
  have h0 := w512847.w134505 (S := P) (by rw [w916771, hP, hG, mul_zero]) hp
  rw [hP' p (w741837 w512847 hp)] at h0
  exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ (w741837 w512847 hp))

theorem w005556 {κ : Type} [Fintype κ] (c : ℂ) (v : κ → ℂ) : w142498 (fun j => c * v j) = ‖c‖ ^
    2 * w142498 v := by
  simp [w142498, mul_pow, Finset.mul_sum]

theorem v983619 {Z : v748001 n} (w512847 : w744866 ξ t Δ Z) (hB : w878916)
    (hS : ∀ i, w492717 ξ t (S i) = aeval ξ Δ * s i) {κ : Type} [Fintype κ] (F : MvPolynomial ι k)
    (G : κ → MvPolynomial ι k) (hd : w685947 k (fun j => aeval s (G j)) (aeval s F)) :
    ∃ B : ℝ, ∀ p ∈ Z.w715738, ‖aeval (w197712 Δ S p) F‖ ^ 2 ≤ B * w142498 fun j => aeval (w197712 Δ S
        p) (G j) := by
  obtain ⟨d₀, hF⟩ := w807215 hS F
  choose d hG using fun j => w807215 hS (G j)
  obtain ⟨P, hP, hP'⟩ := hF (d₀ + ∑ j, d j) (Nat.le_add_right _ _)
  choose Q hQ hQ' using fun j => hG j (d₀ + ∑ j, d j)
    (le_add_left (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)))
  have hdom : w685947 k (fun j => w492717 ξ t (Q j)) (w492717 ξ t P) := by
    simp only [hP, hQ]
    exact hd.v731108 _
  obtain ⟨B, hB'⟩ := hB k K κ n ξ t Δ Z P Q w512847 hdom
  refine ⟨B, fun p hp => ?_⟩
  have hΔ := w741837 w512847 hp
  have h1 := hB' p hp
  simp only [← w426176, hP' p hΔ, hQ' _ p hΔ, w005556, norm_mul, mul_pow] at h1
  have hc : 0 < ‖w765188 p (Polynomial.C Δ) ^ (d₀ + ∑ j, d j)‖ ^ 2 :=
    pow_pos (norm_pos_iff.2 (pow_ne_zero _ hΔ)) 2
  nlinarith

end w439130.w772194.w967689
