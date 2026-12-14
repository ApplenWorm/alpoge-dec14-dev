import P.M51156
import P.M64282

noncomputable section
namespace w439130.w777336
open w351061 NumberField MvPolynomial Module w439130.V w439130.V.w618655 w439130.V.w121505 w439130.w056610 w439130.w534333
open w007911

namespace w085908

variable {g x : ℕ}

theorem w935205 (S : ℕ) : Nat.log 2 ((w630835 1 S : ℕ+) : ℕ) ≤ S * 2 ^ S * S := by
  have e : ((w630835 1 S : ℕ+) : ℕ) = (2 ^ S).factorial ^ S := by
    simp only [w630835, PNat.pow_coe, PNat.mul_coe, PNat.one_coe, one_mul]
    try rfl
  rw [e]
  calc Nat.log 2 ((2 ^ S).factorial ^ S) ≤ Nat.log 2 (2 ^ (S * 2 ^ S * S)) := by
        refine Nat.log_mono_right ?_
        rw [pow_mul, pow_mul]
        exact Nat.pow_le_pow_left (Nat.factorial_le_pow _) S
    _ = S * 2 ^ S * S := Nat.log_pow (by norm_num) _

theorem w246184 (hX : 10 ^ 24 * (g + 2) ^ 2 = x) : size (depth g) = w719260 4 x := by
  rw [depth, hX]
  rfl

theorem w608361 (hX : 10 ^ 24 * (g + 2) ^ 2 = x) : 10 ^ 15 ≤ x ∧ 4 * g + 2 ≤ x ∧ w353121 (g + 1) 2 ≤ x ∧
    (0 + 11) ^ (2 * 9) ≤ x := by
  subst hX
  have hp : 1 ≤ (g + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact le_trans (by norm_num) (Nat.le_mul_of_pos_right (10 ^ 24) hp)
  · nlinarith
  · rw [w353121, show (1000 * (g + 1 + 1)) ^ 2 = 10 ^ 6 * (g + 2) ^ 2 by ring]
    exact Nat.mul_le_mul_right _ (by norm_num)
  · exact le_trans (by norm_num) (Nat.le_mul_of_pos_right (10 ^ 24) hp)

theorem w652155 (hX : 10 ^ 24 * (g + 2) ^ 2 = x) : w554587 g ≤ w719260 4 (x + 1) := by
  have hc := (w608361 hX).2.2.1
  rw [w554587, depth, hX]
  have hs : w719260 2 x + w353121 (g + 1) 2 ≤ w719260 2 (x + 1) :=
    w518564 (h := 1) le_rfl (w768498 hc) le_rfl le_rfl
  exact (w124848 2 hs).trans_eq (w403969 2 (x + 1) 2)

theorem v708517 (hX : 10 ^ 24 * (g + 2) ^ 2 = x) : v655071 g ≤ w719260 5 (x + 2) := by
  rw [v655071]
  exact w738383 (w676935 (w652155 hX) le_rfl)

theorem w645377 (hX : 10 ^ 24 * (g + 2) ^ 2 = x) :
    size (v655071 g + w353121 (v655071 g) 4) ≤ w719260 7 (x + 7) := by
  have hc := v708517 hX
  have w147580 := (w608361 hX).1
  generalize v655071 g = C at hc ⊢
  rw [w353121]
  have w821773 : C + 1 ≤ w719260 5 (x + 3) := w676935 hc (by omega)
  have w850987 : 1000 ≤ w719260 5 x := w768498 (le_trans (by norm_num) w147580)
  have hm : 1000 * (C + 1) ≤ w719260 5 (x + 4) := w383766 w850987 w821773 (by omega) (by omega)
  have w304552 : 1000 * (C + 1) * (1000 * (C + 1)) ≤ w719260 5 (x + 5) := w383766 hm hm (by omega) (by omega)
  have w220255 : (1000 * (C + 1)) ^ 4 ≤ w719260 5 (x + 6) := by
    calc (1000 * (C + 1)) ^ 4 = 1000 * (C + 1) * (1000 * (C + 1)) * (1000 * (C + 1) * (1000 * (C + 1))) := by
          ring
      _ ≤ w719260 5 (x + 6) := w383766 w304552 w304552 (by omega) (by omega)
  have hsum : C + (1000 * (C + 1)) ^ 4 ≤ w719260 5 (x + 7) := w518564 hc w220255 (by omega) (by omega)
  exact (w124848 2 hsum).trans_eq (w403969 5 (x + 7) 2)

theorem w713612 (hX : 10 ^ 24 * (g + 2) ^ 2 = x) :
    size (depth g) * (size (v655071 g + 1) + Nat.log 2 (w381047 g : ℕ) + 3) ≤ w719260 8 (x + 12) := by
  have w147580 := (w608361 hX).1
  have hc1 : v655071 g + 1 ≤ w719260 5 (x + 3) := w676935 (v708517 hX) (by omega)
  have h1 : size (v655071 g + 1) ≤ w719260 8 (x + 9) :=
    w665203 ((w124848 2 hc1).trans_eq (w403969 5 (x + 3) 2)) (by norm_num) (by omega)
  have h2 : Nat.log 2 (w381047 g : ℕ) ≤ w719260 8 (x + 9) := by
    rw [w381047]
    refine (w935205 _).trans ?_
    have hS := w645377 hX
    generalize size (v655071 g + w353121 (v655071 g) 4) = S at hS ⊢
    have w496678 : S ≤ w719260 8 (x + 7) := w665203 hS (by norm_num) le_rfl
    have w109726 : 2 ^ S ≤ w719260 8 (x + 7) := w738383 hS
    have hS2 : S * 2 ^ S ≤ w719260 8 (x + 8) := w383766 w496678 w109726 (by omega) (by omega)
    exact w383766 hS2 w496678 (by omega) (by omega)
  have h3 : 3 ≤ w719260 8 x := w768498 (le_trans (by norm_num) w147580)
  have h12 : size (v655071 g + 1) + Nat.log 2 (w381047 g : ℕ) ≤ w719260 8 (x + 10) :=
    w518564 h1 h2 (by omega) (by omega)
  have hsum : size (v655071 g + 1) + Nat.log 2 (w381047 g : ℕ) + 3 ≤ w719260 8 (x + 11) :=
    w518564 h12 h3 (by omega) (by omega)
  have hd : size (depth g) ≤ w719260 8 (x + 11) := by
    rw [w246184 hX]
    exact w665203 le_rfl (by norm_num) (by omega)
  exact w383766 hd hsum (by omega) (by omega)

theorem w338224 (hF : v817492.w575420) (hX : 10 ^ 24 * (g + 2) ^ 2 = x) : w524489 g ≤ w719260 8 (x + 13) := by
  obtain ⟨w147580, hg, -, hE⟩ := w608361 hX
  have hβ := w652155 hX
  have hG := (hF 0).2.1 9 (2 ^ w554587 g)
  rw [w524489, w333433]
  generalize w554587 g = β at hβ hG ⊢
  generalize (0 + 11) ^ (2 * 9) = E at hE hG
  have w347809 : 0 + 2 ^ β + 2 ≤ 2 ^ (β + 1 + 1) := by
    have e : 2 ^ (β + 1 + 1) = 4 * 2 ^ β := by ring
    have := Nat.one_le_two_pow (n := β)
    omega
  have w117257 : β + 1 + 1 ≤ w719260 4 (x + 3) := w676935 (w676935 hβ le_rfl) le_rfl
  have w370334 : E ≤ w719260 4 x := w768498 hE
  have w462571 : (0 + 2 ^ β + 2) ^ E ≤ w719260 5 (x + 4) :=
    calc (0 + 2 ^ β + 2) ^ E ≤ (2 ^ (β + 1 + 1)) ^ E := Nat.pow_le_pow_left w347809 E
      _ = 2 ^ ((β + 1 + 1) * E) := (pow_mul 2 (β + 1 + 1) E).symm
      _ ≤ w719260 5 (x + 4) := w738383 (w383766 w117257 w370334 (by omega) (by omega))
  have w297803 := hG.trans w462571
  generalize (v817492.w522146 0)^[9] (2 ^ β) = F at w297803 ⊢
  have hB : 2 ^ β ≤ w719260 5 (x + 1) := w738383 hβ
  have h1 : 2 ^ β * F ≤ w719260 5 (x + 5) := w383766 hB w297803 (by omega) (by omega)
  have h2 : 1 + 2 ^ β * F ≤ w719260 5 (x + 6) :=
    w518564 (w768498 (le_trans (by norm_num) w147580)) h1 (by omega) (by omega)
  have h3 : 2 ^ β * (1 + 2 ^ β * F) ≤ w719260 5 (x + 7) := w383766 hB h2 (by omega) (by omega)
  have h4 : g + 1 + 2 ^ β * (1 + 2 ^ β * F) ≤ w719260 5 (x + 8) :=
    w518564 (w768498 (by omega : g + 1 ≤ x)) h3 (by omega) (by omega)
  generalize g + 1 + 2 ^ β * (1 + 2 ^ β * F) = p at h4 ⊢
  have h5 : p + 1 ≤ w719260 5 (x + 9) := w676935 h4 (by omega)
  have hq : (p + 1) * (p + 1) ≤ w719260 5 (x + 10) := w383766 h5 h5 (by omega) (by omega)
  have hq4 : (p + 1) * (p + 1) * ((p + 1) * (p + 1)) ≤ w719260 5 (x + 11) := w383766 hq hq (by omega) (by omega)
  have w055263 : (p + 1) * (p + 1) * ((p + 1) * (p + 1)) * (p + 1) ≤ w719260 5 (x + 12) :=
    w383766 hq4 h5 (by omega) (by omega)
  have w911673 : 10 ^ 15 * (p + 1) ^ 5 ≤ w719260 5 (x + 13) :=
    calc 10 ^ 15 * (p + 1) ^ 5 = 10 ^ 15 * ((p + 1) * (p + 1) * ((p + 1) * (p + 1)) * (p + 1)) := by ring
      _ ≤ w719260 5 (x + 13) := w383766 (w768498 w147580) w055263 (by omega) (by omega)
  exact (w124848 3 w911673).trans_eq (w403969 5 (x + 13) 3)

end w085908

open w085908 in
theorem w930689 : w777336.w085908 := by
  intro hF g d c
  obtain ⟨x, hX⟩ : ∃ x, 10 ^ 24 * (g + 2) ^ 2 = x := ⟨_, rfl⟩
  have hc : c ≤ w719260 8 (x + 12) := w713612 hX
  refine ⟨?_, ?_, ?_, ?_⟩
  · have w428469 : x + 14 ≤ 10 ^ 25 * (g + 1) ^ 2 := by
      rw [← hX]
      nlinarith [Nat.zero_le (g * g)]
    rw [w502590]
    exact (w383766 hc (w338224 hF hX) (by omega) (by omega)).trans (w124848 8 w428469)
  · obtain ⟨m, hM⟩ : ∃ m, 10 ^ 24 * (g + d + 2) ^ 2 = m := ⟨_, rfl⟩
    have hxm : x ≤ m := by
      rw [← hX, ← hM]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
    have hn : g + 1 + d + 1 ≤ m := by
      rw [← hM]
      nlinarith [Nat.zero_le ((g + d) * (g + d))]
    have h4 : 10 ^ 4 ≤ m := by
      rw [← hM]
      nlinarith [Nat.zero_le ((g + d) * (g + d))]
    have w576503 : m + 13 ≤ 10 ^ 25 * (g + d + 1) ^ 2 := by
      rw [← hM]
      nlinarith [Nat.zero_le ((g + d) * (g + d))]
    rw [w160121, w502590]
    generalize g + 1 + d + 1 = n at hn ⊢
    have h1 : n * n ≤ w719260 2 (m + 1) := w383766 (w768498 hn) (w768498 hn) (by omega) (by omega)
    have h2 : n * n * n ≤ w719260 2 (m + 2) := w383766 h1 (w768498 hn) (by omega) (by omega)
    have w570746 : 10 ^ 4 * n ^ 3 ≤ w719260 2 (m + 3) :=
      calc 10 ^ 4 * n ^ 3 = 10 ^ 4 * (n * n * n) := by ring
        _ ≤ w719260 2 (m + 3) := w383766 (w768498       h4) h2 (by omega) (by omega)
    have w462571 : 2 ^ (10 ^ 4 * n ^ 3) ≤ w719260 4 (m + 3) :=
      w665203 (w738383 w570746) (by norm_num) le_rfl
    have w463900 : w554587 g + 1 ≤ w719260 4 (m + 3) := w676935 (w652155 hX) (by omega)
    have hA : 2 ^ (10 ^ 4 * n ^ 3) * (w554587 g + 1) ≤ w719260 4 (m + 4) :=
      w383766 w462571 w463900 (by omega) (by omega)
    have w770440 : w719260 4 (2 ^ (10 ^ 4 * n ^ 3) * (w554587 g + 1)) ≤ w719260 8 (m + 12) :=
      w665203 ((w124848 4 hA).trans_eq (w403969 4 (m + 4) 4)) (by norm_num) (by omega)
    have hc' : c ≤ w719260 8 (m + 12) := w665203 hc le_rfl (by omega)
    exact (w383766 hc' w770440 (by omega) (by omega)).trans (w124848 8 w576503)
  · rw [w246184 hX]
    exact w768498 (w608361 hX).2.1
  · rw [w502590, w452489]
    refine w124848 8 ?_
    have h : (g + 2) ^ 2 + 1 ≤ 10 * (g + 1) ^ 2 := by
      rw [show (g + 2) ^ 2 + 1 = g * g + 4 * g + 5 by ring, show 10 * (g + 1) ^ 2 = 10 * (g * g) + 20 * g + 10 by ring]
      omega
    calc 10 ^ 25 * ((g + 2) ^ 2 + 1) ^ 2 ≤ 10 ^ 25 * (10 * (g + 1) ^ 2) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)
      _ = 10 ^ 27 * (g + 1) ^ 4 := by ring

end w439130.w777336
