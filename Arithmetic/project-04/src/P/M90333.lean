module
public import P.M98743
public import P.M03446
import P.M34984
import P.M43155
import P.M67596
import P.M94054

@[expose] public section

namespace w387988

open UpperHalfPlane Matrix ModularGroup
open scoped MatrixGroups

section Helpers

private lemma w200269 (p : ℕ) (g h : SL(2, ℤ)) :
    (g * h).1.map ((↑) : ℤ → ZMod p) = g.1.map (↑) * h.1.map (↑) := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  exact Matrix.map_mul (f := Int.castRingHom (ZMod p))

private lemma w384233 (p : ℕ) (g : SL(2, ℤ)) {a : Fin 2 → ZMod p} (ha : a ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec a ≠ 0 := by
  intro h
  apply ha
  have h' := congrArg ((g⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ ·) h
  simp only [mulVec_zero] at h'
  rwa [mulVec_mulVec, ← w200269, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one,
    Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec] at h'

private lemma w831199 (p : ℕ) (g : SL(2, ℤ)) (a : Fin 2 → ZMod p) :
    ((-g).1.map ((↑) : ℤ → ZMod p)).mulVec a = -((g.1.map ((↑) : ℤ → ZMod p)).mulVec a) := by
  rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.map_neg _ Int.cast_neg, Matrix.neg_mulVec]

private lemma w013439 (p : ℕ) (a : Fin 2 → ZMod p) :
    ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec a = a := by
  rw [Matrix.SpecialLinearGroup.coe_one, Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]

private lemma w337925 {p c : ℕ} [Fact p.Prime] {U : SL(2, ℤ)} (hU : U ∈ w270725 c)
    (a : Fin 2 → ZMod p) :
    w102959 p ((U.1.map ((↑) : ℤ → ZMod p)).mulVec a) (w130661 c) =
      w071800 U (w130661 c) ^ 2 * w102959 p a (w130661 c) := by
  have h := w556463 p U a (w130661 c)
  rwa [(w976367 c U).2 hU] at h

private lemma w751489 (w146387 : w670075) {p c : ℕ} [Fact p.Prime]
    {a b : Fin 2 → ZMod p} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : ∀ U ∈ w270725 c, b ≠ (U.1.map ((↑) : ℤ → ZMod p)).mulVec a)
    (hj : w949631 (w130661 c) ∈ w012249 p) {U : SL(2, ℤ)}
    (hU : U ∈ w270725 c) (hU' : -U ∈ w270725 c) :
    w102959 p b (w130661 c) ≠
        w102959 p ((U.1.map ((↑) : ℤ → ZMod p)).mulVec a) (w130661 c) ∧
      ∃ m : ℕ, IsIntegral (w012249 p) ((p : ℂ) ^ m /
        w579167 p b ((U.1.map ((↑) : ℤ → ZMod p)).mulVec a) (w130661 c)) := by
  have h₀ := w384233 p U ha
  have h₁ := hab U hU
  have h₂ : b ≠ -((U.1.map ((↑) : ℤ → ZMod p)).mulVec a) := by
    rw [← w831199]
    exact hab _ hU'
  exact ⟨w475658 p _ _ hb h₀ h₁ h₂ _,
    w048149 w146387 hb h₀ h₁ h₂ hj⟩

private lemma w823599 {p : ℕ} {a b : Fin 2 → ZMod p} {τ : ℍ}
    (h : w102959 p b τ ≠ w102959 p a τ) : w579167 p b a τ ≠ 0 :=
  div_ne_zero (pow_ne_zero _ (sub_ne_zero.2 h)) (pow_ne_zero _ (w803799 τ))

private lemma w708534 {p : ℕ} [Fact p.Prime] {u v K W : ℂ} (c : ℕ)
    (hK : (6 : ℂ) ^ 48 = K * c) (hD : (u - v) ^ 12 = K * W) (hK0 : K ≠ 0) (w547309 : W ≠ 0) {m : ℕ}
    (hW : IsIntegral (w012249 p) ((p : ℂ) ^ m / W)) :
    u ≠ v ∧ ∃ n : ℕ, IsIntegral (w012249 p) ((6 * p : ℂ) ^ n / (u - v)) := by
  have hKW : K * W ≠ 0 := mul_ne_zero hK0 w547309
  have hD0 : u - v ≠ 0 := fun h => hKW (by rw [← hD, h, zero_pow (by norm_num)])
  refine ⟨sub_ne_zero.1 hD0, m + 4, ?_⟩
  have hc : IsIntegral (w012249 p)
      (((c * 6 ^ (12 * m) * p ^ (11 * m + 48) : ℕ)) : ℂ) := by
    exact isIntegral_natCast (R := w012249 p) (B := ℂ) _
  refine IsIntegral.of_pow (n := 12) (by norm_num) ?_
  have e : ((6 * p : ℂ) ^ (m + 4) / (u - v)) ^ 12 =
      (((c * 6 ^ (12 * m) * p ^ (11 * m + 48) : ℕ)) : ℂ) * ((p : ℂ) ^ m / W) := by
    rw [div_pow, hD, mul_div_assoc', div_eq_div_iff hKW w547309]
    push_cast
    linear_combination ((6 : ℂ) ^ (12 * m) * (p : ℂ) ^ (12 * m + 48) * W) * hK
  rw [e]
  exact hc.mul hW

end Helpers

private lemma w053290 (w146387 : w670075) {p : ℕ} [Fact p.Prime]
    {a b : Fin 2 → ZMod p} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : ∀ U ∈ w270725 0, b ≠ (U.1.map ((↑) : ℤ → ZMod p)).mulVec a) :
    w709496 2 p b (w130661 0) ≠ w709496 2 p a (w130661 0) ∧
      ∃ m : ℕ, IsIntegral (w012249 p) ((6 * p : ℂ) ^ m /
        (w709496 2 p b (w130661 0) - w709496 2 p a (w130661 0))) := by
  have hj : w949631 (w130661 0) ∈ w012249 p := by
    rw [w362515, w002640]
    exact zero_mem _
  have h1 : (1 : SL(2, ℤ)) ∈ w270725 0 := w351488 0
  have hm1 : (-1 : SL(2, ℤ)) ∈ w270725 0 := by simp [w270725]
  have hR : S * T ∈ w270725 0 := by simp [w270725]
  have hR' : -(S * T) ∈ w270725 0 := by simp [w270725]
  have hQ : T⁻¹ * S ∈ w270725 0 := by simp [w270725]
  have hQ' : -(T⁻¹ * S) ∈ w270725 0 := by simp [w270725]
  obtain ⟨ω, w860269⟩ : ∃ ω : ℂ, (w130661 0 : ℂ) = ω := ⟨_, rfl⟩
  have hω : ω ^ 2 = -ω - 1 := by
    rw [← w860269, w362515]
    exact UpperHalfPlane.ρ_sq
  have hfR : w071800 (S * T) (w130661 0) = ω + 1 := by
    simp [w071800, ModularGroup.coe_S, ModularGroup.coe_T, w860269]
  have w606310 : w071800 (T⁻¹ * S) (w130661 0) = ω := by
    simp [w071800, ModularGroup.coe_S, w860269]
  have h4 : ω ^ 4 = ω := by linear_combination (ω * (ω - 1)) * hω
  have w700684 : ω - 1 ≠ 0 := by
    intro h
    have w588651 := (w130661 0).im_pos
    rw [← UpperHalfPlane.coe_im, w860269, sub_eq_zero.1 h] at w588651
    simp at w588651
  have w148024 : w235363 (w130661 0) = 0 := by
    have h := (w392639 (T⁻¹ * S) (w130661 0)).1
    rw [(w976367 0 _).2 hQ, w606310] at h
    have h' : (ω - 1) * w235363 (w130661 0) = 0 := by
      linear_combination (-1 : ℂ) * h - w235363 (w130661 0) * h4
    exact (mul_eq_zero.1 h').resolve_left w700684
  have hC : w325411 (w130661 0) ^ 2 = -(1728 * w062041 (w130661 0)) := by
    simp only [w062041, w148024]
    ring
  have hΔ := w803799 (w130661 0)
  have hx1 := w337925 (p := p) hR a
  rw [hfR, show (ω + 1) ^ 2 = ω by linear_combination hω] at hx1
  have hx2 := w337925 (p := p) hQ a
  rw [w606310] at hx2
  obtain ⟨hne1, n1, hn1⟩ := w751489 w146387 ha hb hab hj h1 hm1
  obtain ⟨hne2, w570428, hn2⟩ := w751489 w146387 ha hb hab hj hR hR'
  obtain ⟨w350953, w074350, hn3⟩ := w751489 w146387 ha hb hab hj hQ hQ'
  rw [w013439] at hne1 hn1
  have hW : IsIntegral (w012249 p) ((p : ℂ) ^ (n1 + w570428 + w074350) /
      (w579167 p b a (w130661 0) *
        w579167 p b (((S * T).1.map ((↑) : ℤ → ZMod p)).mulVec a) (w130661 0) *
        w579167 p b (((T⁻¹ * S).1.map ((↑) : ℤ → ZMod p)).mulVec a) (w130661 0))) := by
    rw [pow_add, pow_add, mul_div_mul_comm, mul_div_mul_comm]
    exact (hn1.mul hn2).mul hn3
  have w547309 := mul_ne_zero (mul_ne_zero (w823599 hne1)
    (w823599 hne2)) (w823599 w350953)
  have hD : (w709496 2 p b (w130661 0) - w709496 2 p a (w130661 0)) ^ 12 =
      (1728 : ℂ) ^ 6 * (w579167 p b a (w130661 0) *
        w579167 p b (((S * T).1.map ((↑) : ℤ → ZMod p)).mulVec a) (w130661 0) *
        w579167 p b (((T⁻¹ * S).1.map ((↑) : ℤ → ZMod p)).mulVec a) (w130661 0)) := by
    simp only [w709496, w579167, hx1, hx2]
    generalize w102959 p a (w130661 0) = X
    generalize w102959 p b (w130661 0) = Y
    generalize w325411 (w130661 0) = C at hC ⊢
    generalize w062041 (w130661 0) = Δ at hC hΔ ⊢
    have hfac : (Y - X) * (Y - ω * X) * (Y - ω ^ 2 * X) = Y ^ 3 - X ^ 3 := by
      linear_combination (-X * Y ^ 2 + ω * X ^ 2 * Y - (ω - 1) * X ^ 3) * hω
    rw [show C * Y ^ 3 / Δ - C * X ^ 3 / Δ =
      C * ((Y - X) * (Y - ω * X) * (Y - ω ^ 2 * X)) / Δ by rw [hfac]; ring]
    rw [div_pow, mul_pow, show C ^ 12 = (C ^ 2) ^ 6 by ring, hC]
    generalize (1728 : ℂ) = k
    field_simp
  exact w708534 (2 ^ 12 * 3 ^ 30) (by norm_num) hD (by norm_num) w547309 hW

private lemma w686166 (w146387 : w670075) {p : ℕ} [Fact p.Prime] {c : ℕ} (hc : c ≠ 0)
    {a b : Fin 2 → ZMod p} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : ∀ U ∈ w270725 c, b ≠ (U.1.map ((↑) : ℤ → ZMod p)).mulVec a) :
    w709496 1 p b (w130661 c) ≠ w709496 1 p a (w130661 c) ∧
      ∃ m : ℕ, IsIntegral (w012249 p) ((6 * p : ℂ) ^ m /
        (w709496 1 p b (w130661 c) - w709496 1 p a (w130661 c))) := by
  have w167635 : w130661 c = UpperHalfPlane.I := by simp [w130661, hc]
  have hj : w949631 (w130661 c) ∈ w012249 p := by
    rw [w167635, w308344]
    exact_mod_cast natCast_mem (w012249 p) 1728
  have h1 : (1 : SL(2, ℤ)) ∈ w270725 c := w351488 c
  have hm1 : (-1 : SL(2, ℤ)) ∈ w270725 c := by simp [w270725, hc]
  have hS : S ∈ w270725 c := by simp [w270725, hc]
  have hS' : -S ∈ w270725 c := by simp [w270725, hc]
  have w296595 : w071800 S (w130661 c) = Complex.I := by
    simp [w071800, ModularGroup.coe_S, w167635]
  have w398751 : Complex.I ^ 6 = -1 := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, Complex.I_sq]
    norm_num
  have w833170 : w325411 (w130661 c) = 0 := by
    have h := (w392639 S (w130661 c)).2.1
    rw [(w976367 c _).2 hS, w296595, w398751] at h
    linear_combination h / 2
  have hC : w235363 (w130661 c) ^ 3 = 1728 * w062041 (w130661 c) := by
    simp only [w062041, w833170]
    ring
  have hΔ := w803799 (w130661 c)
  have hx1 := w337925 (p := p) hS a
  rw [w296595, Complex.I_sq] at hx1
  obtain ⟨hne1, n1, hn1⟩ := w751489 w146387 ha hb hab hj h1 hm1
  obtain ⟨hne2, w570428, hn2⟩ := w751489 w146387 ha hb hab hj hS hS'
  rw [w013439] at hne1 hn1
  have hW : IsIntegral (w012249 p) ((p : ℂ) ^ (n1 + w570428) /
      (w579167 p b a (w130661 c) *
        w579167 p b ((S.1.map ((↑) : ℤ → ZMod p)).mulVec a) (w130661 c))) := by
    rw [pow_add, mul_div_mul_comm]
    exact hn1.mul hn2
  have w547309 := mul_ne_zero (w823599 hne1) (w823599 hne2)
  have hD : (w709496 1 p b (w130661 c) - w709496 1 p a (w130661 c)) ^ 12 =
      (1728 : ℂ) ^ 8 * (w579167 p b a (w130661 c) *
        w579167 p b ((S.1.map ((↑) : ℤ → ZMod p)).mulVec a) (w130661 c)) := by
    simp only [w709496, w579167, hx1]
    generalize w102959 p a (w130661 c) = X
    generalize w102959 p b (w130661 c) = Y
    generalize w235363 (w130661 c) = C at hC ⊢
    generalize w062041 (w130661 c) = Δ at hC hΔ ⊢
    rw [show C ^ 2 * Y ^ 2 / Δ - C ^ 2 * X ^ 2 / Δ =
      C ^ 2 * ((Y - X) * (Y - -1 * X)) / Δ by ring]
    rw [div_pow, mul_pow, show (C ^ 2) ^ 12 = (C ^ 3) ^ 8 by ring, hC]
    generalize (1728 : ℂ) = k
    field_simp
  exact w708534 (3 ^ 24) (by norm_num) hD (by norm_num) w547309 hW

theorem w956469 (w146387 : w670075) {p : ℕ}
    [Fact p.Prime] {c : ℕ} {a b : Fin 2 → ZMod p} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : ∀ U ∈ w270725 c, b ≠ (U.1.map ((↑) : ℤ → ZMod p)).mulVec a) :
    w709496 (w944130 c) p b (w130661 c) ≠ w709496 (w944130 c) p a (w130661 c) ∧
      ∃ m : ℕ, IsIntegral (w012249 p) ((6 * p : ℂ) ^ m /
        (w709496 (w944130 c) p b (w130661 c) -
          w709496 (w944130 c) p a (w130661 c))) := by
  by_cases hc : c = 0
  · subst hc
    rw [show w944130 0 = 2 from rfl]
    exact w053290 w146387 ha hb hab
  · rw [show w944130 c = 1 by simp [w944130, hc]]
    exact w686166 w146387 hc ha hb hab

end w387988
