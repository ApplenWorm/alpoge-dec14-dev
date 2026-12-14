import P.M91223

noncomputable section
namespace w439130.V.w121505.w416015.w139989
open MvPolynomial NumberField Module Matrix Height w439130.V.v817492 w439130.V.w618655 w439130.V.w121505
open Fintype (card)

private theorem w192531 (a β : ℕ) :
    w442725 a β = 2 ^ (4096 * ((a + 11) ^ 163 * (β + 1) + 6)) := by
  rw [w442725, w314825, w252182, Nat.log_pow (by norm_num), ← pow_mul]
  generalize (a + 11) ^ 163 * (β + 1) = E
  exact congrArg (2 ^ ·) (by ring)

private theorem w259213 (a β : ℕ) :
    2 ^ (β + 2) * a ^ 2 * (a ^ 2 + 4) ^ 2 ≤ 2 ^ (β + 6 * a + 6) := by
  have ht : a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self
  have h1 : a ^ 2 ≤ (2 ^ a) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2 : a ^ 2 + 4 ≤ 4 * (2 ^ a) ^ 2 := by nlinarith
  have h3 : (a ^ 2 + 4) ^ 2 ≤ (4 * (2 ^ a) ^ 2) ^ 2 := Nat.pow_le_pow_left h2 2
  have he : 2 ^ (β + 6 * a + 6) = 2 ^ (β + 2) * (2 ^ a) ^ 2 * (4 * (2 ^ a) ^ 2) ^ 2 := by
    rw [show β + 6 * a + 6 = (β + 2) + 2 * a + (4 + 4 * a) by ring, pow_add, pow_add]
    ring
  rw [he]
  exact Nat.mul_le_mul (Nat.mul_le_mul le_rfl h1) h3

private theorem w522485 (a β : ℕ) :
    2 ^ (β + 2) * a ^ 2 * (a ^ 2 + 4) ^ 2 ≤ w442725 a β := by
  refine (w259213 a β).trans ?_
  rw [w192531]
  refine Nat.pow_le_pow_right (by norm_num) ?_
  set E := (a + 11) ^ 163 * (β + 1)
  have h1 : a + 11 ≤ (a + 11) ^ 163 := Nat.le_self_pow (by norm_num) _
  have h2 : a + β + 11 ≤ E := by
    have : (a + 11) * (β + 1) ≤ E := Nat.mul_le_mul h1 le_rfl
    nlinarith
  omega

private theorem w125464 (A L : ℕ) (hL : 0 < L) : L + w353121 A 1 + w353121 A 1 ≤ w353121 A 9 * L := by
  unfold w353121
  set c := 1000 * (A + 1)
  have hc : 1000 ≤ c := by omega
  have w376869 : 3 ≤ c ^ 8 := le_trans (by omega) (Nat.le_self_pow (by norm_num) c |>.trans' hc)
  have w004267 : c ^ 9 = c * c ^ 8 := by ring
  rw [pow_one, w004267]
  have : c * 3 ≤ c * c ^ 8 := Nat.mul_le_mul le_rfl w376869
  nlinarith

private theorem w526424 (hR : w311652) (𝒢 : Germ ℚ) (a β X L : ℕ) (J : ℝ)
    (hD : 𝒢.w262278 (w442725 a β) X L (depth a β * L) J) :
    𝒢.w262278 (w442725 a β) X (L + w353121 (w442725 a β) 1 + w353121 (w442725 a β) 1)
      (v490912 (a ^ 2 + 1) (w442725 a β) * (L + w353121 (w442725 a β) 1 + w353121 (w442725 a β) 1)) J := by
  have ⟨hs, w748681, hL, _⟩ := hD
  refine ((hR ℚ 𝒢 (w442725 a β) X L).2.2.2.2.2.2 _ J hD).2 _ _ _ hs (by omega) (by omega) |>.1 ?_
  unfold depth
  calc v490912 (a ^ 2 + 1) (w442725 a β) * (L + w353121 (w442725 a β) 1 + w353121 (w442725 a β) 1)
      ≤ v490912 (a ^ 2 + 1) (w442725 a β) * (w353121 (w442725 a β) 9 * L) :=
        Nat.mul_le_mul le_rfl (w125464 _ L hL)
    _ = w353121 (w442725 a β) 9 * v490912 (a ^ 2 + 1) (w442725 a β) * L := by ring

theorem w146021 : w233527 := by
  intro hR hF 𝒢 a β X L N J f₀ ha hs hD w397415 w149453
  have hk := w522485 a β
  have w532320 : 0 < 2 ^ (β + 2) * a ^ 2 * (a ^ 2 + 4) ^ 2 := by positivity
  have h := hF 𝒢 (a ^ 2) (w442725 a β) (2 ^ (β + 2) * a ^ 2 * (a ^ 2 + 4) ^ 2) X
    (L + w353121 (w442725 a β) 1 + w353121 (w442725 a β) 1) J (Fin N) f₀ hs w532320 hk (w526424 hR 𝒢 a β X L J hD)
    w397415 w149453
  convert h using 2
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  push_cast
  field_simp

end w439130.V.w121505.w416015.w139989
