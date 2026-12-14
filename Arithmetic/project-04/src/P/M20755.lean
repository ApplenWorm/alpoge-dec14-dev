import P.M71246
import P.M95958
import P.M79720

namespace w439130.v850939.v567216

open w387988 w387988.v622112 w439130.v850939.v611333 Module NumberField

theorem w633722 {a b c : ℕ} (ha : a + 1 ≤ c) (hb : b + 10 ≤ a) (h4 : 4 ≤ a) :
    1000 * 2 ^ 2 ^ a + (2 ^ 2 ^ b) ^ 600 + 20 ≤ 2 ^ 2 ^ c := by
  have h1 : (2 ^ 2 ^ b) ^ 600 ≤ 2 ^ 2 ^ a := by
    rw [← pow_mul]
    refine Nat.pow_le_pow_right two_pos (le_trans ?_ (Nat.pow_le_pow_right two_pos hb))
    rw [pow_add]
    exact Nat.mul_le_mul_left _ (by norm_num)
  have h2 : 2 ^ 2 ^ 4 ≤ 2 ^ 2 ^ a := Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h4)
  have h3 : 2 ^ 2 ^ a * 2 ^ 2 ^ a ≤ 2 ^ 2 ^ c := by
    rw [← pow_add, ← mul_two, ← pow_succ]
    exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos ha)
  have h5 := Nat.mul_le_mul_right (2 ^ 2 ^ a) h2
  omega

theorem w635175 {d : ℕ} (hd : 1 ≤ d) :
    w565234 w263499 d + 20 ≤ 2 ^ 2 ^ 2 ^ (360 * d ^ 2 + 13) := by
  have h1 : 6 * (60 * d ^ 2) = 360 * d ^ 2 := by ring
  have h2 : 2 ^ (d + 2) ≤ 2 ^ (360 * d ^ 2) := Nat.pow_le_pow_right two_pos (by nlinarith)
  have h3 : 0 < 2 ^ d := Nat.two_pow_pos d
  unfold w565234 w263499 w921699
  rw [h1]
  rw [pow_add] at h2
  refine w633722 ?_ (by omega) (by omega)
  rw [pow_add]
  omega

theorem w362575 (h : w472721 (w565234 w263499)) : w882379 := by
  intro F _ _ W p hΔ w624850 hp hB
  have hlt := (w635175 finrank_pos).trans_lt hB
  by_cases hD : (p : ℤ) ∣ discr F
  · obtain ⟨e, he, hg⟩ := h F W p hΔ w624850 hp (lt_of_le_of_lt (Nat.le_add_right _ _) hlt)
    exact ⟨e, he, fun g w557112 => hg ⟨g, w557112.resolve_right (not_not.2 hD)⟩⟩
  · obtain ⟨e, he, hg⟩ := w492668 h F W p hΔ w624850 hp hlt hD
    exact ⟨e, he, fun g _ => hg g⟩

theorem w022145
    (h : ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N m : ℕ),
      finrank ℚ K ≤ m → w182528 W → w733392.w434398 W N → (N : ℝ) ≤ 6 * (10 ^ 1800) ^ 2 *
        (2 * 180 * (w733392.w176945 (w822206 (6 * m)) 1 (finrank ℚ K) : ℝ) ^ (w733392.w456038 + 2)) ^ (2 * 180 : ℝ)) :
    w873721 w263499 := by
  intro F _ _ W T m hΔ w624850 hm hT
  have : W.IsElliptic := ⟨hΔ.isUnit⟩
  have h1 := h F W (addOrderOf T) m hm w624850 ⟨T, rfl, hT⟩
  rw [show (2 * 180 : ℝ) = (360 : ℕ) by norm_num, Real.rpow_natCast] at h1
  refine le_trans ?_ (w009571 hm)
  generalize w733392.w456038 + 2 = k at h1 ⊢
  exact_mod_cast h1

end w439130.v850939.v567216
