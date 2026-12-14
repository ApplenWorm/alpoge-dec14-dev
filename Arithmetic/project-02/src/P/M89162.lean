import P.M91223

noncomputable section
namespace w439130.V.w121505.w416015.w139989
open w439130.V.w121505

namespace w371569

theorem w251181 (A k : ℕ) (hk : k ≤ 6) : 1 + w353121 A 1 + w353121 A k ≤ w353121 A 9 := by
  unfold w353121
  have hB : 2 ≤ 1000 * (A + 1) := by omega
  generalize 1000 * (A + 1) = B at hB ⊢
  have h1 : B ^ 1 ≤ B ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hk' : B ^ k ≤ B ^ 6 := Nat.pow_le_pow_right (by omega) hk
  have h3 : 2 ^ 3 ≤ B ^ 3 := Nat.pow_le_pow_left hB 3
  have w911673 : 1 ≤ B ^ 6 := Nat.one_le_pow _ _ (by omega)
  have w004267 : B ^ 9 = B ^ 6 * B ^ 3 := by ring
  have w661768 : B ^ 6 * 2 ^ 3 ≤ B ^ 6 * B ^ 3 := Nat.mul_le_mul_left _ h3
  omega

theorem w058930 (A k L m : ℕ) (hk : k ≤ 6) (hL : 0 < L) (hm : 0 < m) :
    L + w353121 A 1 + w353121 A k ≤ w353121 A 9 * m * L := by
  have hc := w251181 A k hk
  calc L + w353121 A 1 + w353121 A k ≤ (1 + w353121 A 1 + w353121 A k) * L := by nlinarith
    _ ≤ w353121 A 9 * L := Nat.mul_le_mul_right _ hc
    _ ≤ w353121 A 9 * m * L := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right    _ hm)

end w371569

open w371569 in
theorem w548780 : w371569 := by
  intro hR hM 𝒢 a β X L J _ hD
  have w390116 := (hR ℚ 𝒢 (w442725 a β) X L).2.2.2.2.2.2 (depth a β * L) J hD
  obtain ⟨hs, w748681, hL, -⟩ := hD
  have hm : 0 < v490912 (a ^ 2 + 1) (w442725 a β) :=
    ((hM.1 (a ^ 2 + 1) (a ^ 2 + 1) (w442725 a β) (w442725 a β) le_rfl le_rfl).2.2.2.2).1
  obtain ⟨-, w262821, -⟩ := w390116.2 (w442725 a β) (L + w353121 (w442725 a β) 1) 0 hs (by omega) (by omega)
  have hk (k : ℕ) (hk : k ≤ 6) : L + w353121 (w442725 a β) 1 + w353121 (w442725 a β) k ≤ depth a β * L := by
    unfold depth
    exact w058930 _ k L _ hk hL hm
  exact ⟨w262821 6 (hk 6 le_rfl), w262821 2 (hk 2 (by norm_num))⟩

end w439130.V.w121505.w416015.w139989
