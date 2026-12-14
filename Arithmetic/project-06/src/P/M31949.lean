import P.M05927
import P.M20535

noncomputable section
namespace w439130.w335420
open w351061 w439130.V w439130.V.w618655 w439130.V.w121505 w439130.w777336.w007911 w670162

namespace w112548

variable {P a k : ℕ}

theorem w206448 (hP : 1 ≤ P) {y t : ℕ} (ha : a ≤ P ^ w719260 1 y) (hk : k ≤ w719260 1 t) :
    a ^ k ≤ P ^ w719260 1 (y + t) :=
  (w003604 ha k).trans (Nat.pow_le_pow_right hP ((Nat.mul_le_mul_left _ hk).trans_eq (pow_add 2 y t).symm))

theorem w949211 (g : ℕ) : 10 ^ 15 ≤ w353121 g 5 ∧ g + 1 ≤ w353121 g 5 ∧ w353121 g 3 ≤ w353121 g 5 ∧ w353121 g 4 ≤ w353121 g 5 := by
  unfold w353121
  refine ⟨?_, le_trans (by omega) (Nat.le_self_pow (by norm_num) _), Nat.pow_le_pow_right (by omega) (by norm_num),
    Nat.pow_le_pow_right (by omega) (by norm_num)⟩
  calc 10 ^ 15 = 1000 ^ 5 := by norm_num
    _ ≤ (1000 * (g + 1)) ^ 5 := Nat.pow_le_pow_left (by omega) 5

theorem w979026 (g j : ℕ) : 2 ^ w456168 g j ≤ (j + 2) ^ w719260 1 (w353121 g 5 + 2) := by
  have hl : 2 ^ Nat.log 2 (j + 1) ≤ j + 1 := Nat.pow_log_le_self 2 (by omega)
  have w667311 : 2 ^ (Nat.log 2 (j + 1) + 1) ≤ (j + 2) ^ 2 := by
    rw [pow_succ]
    nlinarith
  rw [w456168, pow_add]
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left (show 2 ≤ j + 2 by omega) _) w667311).trans ?_
  rw [← pow_add]
  refine Nat.pow_le_pow_right (by omega) ?_
  change 2 ^ w353121 g 5 + 2 ≤ 2 ^ (w353121 g 5 + 2)
  have h1 := Nat.one_le_two_pow (n := w353121 g 5)
  have e : 2 ^ (w353121 g 5 + 2) = 2 ^ w353121 g 5 * 4 := by rw [pow_add]; norm_num
  omega

end w112548

open w112548 in
theorem w405656 : w335420.w112548 := by
  intro hF g j
  obtain ⟨w147580, hg, h3, h4⟩ := w949211 g
  have hP : 2 ≤ j + 2 := by omega
  have hB := w979026 g j
  have hG := (hF 0).2.1 9 (2 ^ w456168 g j)
  have hE : (0 + 11) ^ (2 * 9) ≤ w719260 1 64 := by
    change _ ≤ 2 ^ 64
    norm_num
  have e2 : 2 * 10 ^ 15 * (g + 1) ^ 5 = 2 * w353121 g 5 := by
    unfold w353121
    ring
  rw [w752950, w544595, e2, w333433]
  generalize 2 ^ w456168 g j = B at hB hG ⊢
  generalize (0 + 11) ^ (2 * 9) = E at hE hG
  generalize (v817492.w522146 0)^[9] B = F at hG ⊢
  generalize w353121 g 3 = w915672 at h3 ⊢
  generalize w353121 g 4 = w905775 at h4 ⊢
  generalize w353121 g 5 = W at w147580 hg h3 h4 hB ⊢
  have hT : ∀ {c : ℕ}, c ≤ W → c ≤ (j + 2) ^ w719260 1 W := fun h => w747136 hP (w768498 h)
  have w390048 : 2 ≤ W := by linarith
  have h1 : 0 + B + 2 ≤ (j + 2) ^ w719260 1 (W + 3) := by
    rw [Nat.zero_add]
    exact w605068 (h := 0) hP hB (hT w390048) (by omega) (by omega)
  have h2 : F ≤ (j + 2) ^ w719260 1 (W + 3 + 64) := hG.trans (w206448 (by omega) h1 hE)
  have w977972 : B * F ≤ (j + 2) ^ w719260 1 (W + 68) := w620558 (h := 0) hP hB h2 (by omega) (by omega)
  have w110434 : 1 + B * F ≤ (j + 2) ^ w719260 1 (W + 69) :=
    w605068 (h := 0) hP (hT (by omega)) w977972 (by omega) (by omega)
  have h5 : B * (1 + B * F) ≤ (j + 2) ^ w719260 1 (W + 70) := w620558 (h := 0) hP hB w110434 (by omega) (by omega)
  have w911673 : g + B * (1 + B * F) ≤ (j + 2) ^ w719260 1 (W + 71) :=
    w605068 (h := 0) hP (hT (by omega)) h5 (by omega) (by omega)
  have h7 : g + B * (1 + B * F) + 1 ≤ (j + 2) ^ w719260 1 (W + 72) :=
    w605068 (h := 0) hP w911673 (hT (by omega)) (by omega) (by omega)
  have w376869 : (g + B * (1 + B * F) + 1) ^ 5 ≤ (j + 2) ^ w719260 1 (W + 72 + 3) :=
    w206448 (by omega) h7 (by change 5 ≤ 2 ^ 3; norm_num)
  have hA : 10 ^ 15 * (g + B * (1 + B * F) + 1) ^ 5 ≤ (j + 2) ^ w719260 1 (W + 76) :=
    w620558 (h := 0) hP (hT w147580) w376869 (by omega) (by omega)
  generalize 10 ^ 15 * (g + B * (1 + B * F) + 1) ^ 5 = A at hA ⊢
  have w148024 : 2 ^ w905775 ≤ (j + 2) ^ w719260 1 W := w019320 hP (w768498 h4)
  have hM : w915672 + 2 ^ w905775 + 1 + 1 ≤ (j + 2) ^ w719260 1 (W + 3) :=
    w605068 (h := 0) (z := W + 3) hP
      (w605068 (h := 0) (z := W + 2) hP (w605068 (h := 0) (z := W + 1) hP (hT h3) w148024
        (by omega) (by omega)) (hT (by omega)) (by omega) (by omega)) (hT (by omega)) (by omega) (by omega)
  have hs : A + (w915672 + 2 ^ w905775 + 1 + 1) + 1 ≤ (j + 2) ^ w719260 1 (W + 78) :=
    w605068 (h := 0) hP (w605068 (h := 0) (z := W + 77) hP hA hM (by omega) (by omega))
      (hT (by omega)) (by omega) (by omega)
  have w012486 : w719260 1 (W + 78) ≤ 2 ^ (2 * W) := Nat.pow_le_pow_right (n := 2) (by norm_num) (show W + 78 ≤ 2 * W by linarith)
  have w033666 : w719260 4 w905775 = w719260 3 (2 ^ w905775) := (w403969 1 w905775 3).symm
  calc w719260 3 A + (w719260 3 w915672 + w719260 4 w905775 + 1) ≤ w719260 3 A + w719260 3 (w915672 + 2 ^ w905775 + 1 + 1) := by
        rw [w033666]
        exact Nat.add_le_add_left (w676935 (w064178 2 w915672 (2 ^ w905775)) le_rfl) _
    _ ≤ w719260 3 (A + (w915672 + 2 ^ w905775 + 1 + 1) + 1) := w064178 2 _ _
    _ ≤ _ := w124848 3 (hs.trans (Nat.pow_le_pow_right (by omega) w012486))

end w439130.w335420
