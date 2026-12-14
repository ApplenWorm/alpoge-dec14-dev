import Mathlib
import P.M18978
import P.M11879

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.G.w688363

noncomputable section

theorem w090716 (τ : ℂ) (a0 w277002 c0 : ℤ) (ha0 : a0 ≠ 0)
    (hq : (a0 : ℂ) * τ ^ 2 + (w277002 : ℂ) * τ + (c0 : ℂ) = 0) :
    ∃ a b c : ℤ, 0 < a ∧ (∀ e : ℤ, e ∣ a → e ∣ b → e ∣ c → IsUnit e) ∧
      (a : ℂ) * τ ^ 2 + (b : ℂ) * τ + (c : ℂ) = 0 := by
  obtain ⟨a1, w747348, c1, k, hk, rfl, rfl, rfl, hp⟩ := w099071.J.w451247.w957400 (b := w277002) (c := c0) ha0
  have w094685 : (a1 : ℂ) * τ ^ 2 + (w747348 : ℂ) * τ + (c1 : ℂ) = 0 := by
    have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
    have e : (k : ℂ) * ((a1 : ℂ) * τ ^ 2 + (w747348 : ℂ) * τ + (c1 : ℂ)) = 0 := by
      push_cast at hq
      linear_combination hq
    rcases mul_eq_zero.mp e with e | e
    · exact absurd e hk'
    · exact e
  have w350689 : a1 ≠ 0 := by
    rintro rfl
    exact ha0 (by simp)
  rcases lt_or_gt_of_ne w350689 with h | h
  · refine ⟨-a1, -w747348, -c1, by omega, fun e h1 h2 h3 => hp e ((dvd_neg).mp h1) ((dvd_neg).mp h2)
      ((dvd_neg).mp h3), ?_⟩
    push_cast
    linear_combination -w094685
  · exact ⟨a1, w747348, c1, h, hp, w094685⟩

theorem w714134 {A : ℝ} (hA : 0 ≤ A) (B : ℕ) {m n : ℕ} (h : m ≤ n) :
    w733392.w176945 A B m ≤ w733392.w176945 A B n := by
  unfold w733392.w176945
  apply Nat.ceil_mono
  have hmn : (6 * (m : ℝ)) ≤ 6 * (n : ℝ) := by
    have : (m : ℝ) ≤ n := by exact_mod_cast h
    linarith
  have hp : (6 * (m : ℝ)) ^ (B + 4) ≤ (6 * (n : ℝ)) ^ (B + 4) :=
    pow_le_pow_left₀ (by positivity) hmn _
  have w890781 : (0 : ℝ) ≤ 1024 * A := by linarith
  exact mul_le_mul_of_nonneg_left hp w890781

theorem w214810 {A : ℝ} (hA : 0 ≤ A) (B : ℕ) {d' d : ℕ} (h : d' ≤ 12 * d) {C : ℝ} (hC : 0 ≤ C) :
    (8 * (6 * (d' : ℝ)) * (w733392.w176945 A B (6 * d') : ℝ) ^ w733392.w456038 + C) ^ 4 ≤ w468464 A B d C := by
  unfold w468464
  have h1 : 6 * (d' : ℝ) ≤ 72 * (d : ℝ) := by
    have : (d' : ℝ) ≤ 12 * d := by exact_mod_cast h
    linarith
  have h2 : (w733392.w176945 A B (6 * d') : ℝ) ≤ (w733392.w176945 A B (72 * d) : ℝ) := by
    exact_mod_cast w714134 hA B (by omega)
  have h3 : (w733392.w176945 A B (6 * d') : ℝ) ^ w733392.w456038 ≤ (w733392.w176945 A B (72 * d) : ℝ) ^ w733392.w456038 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) h2 _
  have h4 : 6 * (d' : ℝ) * (w733392.w176945 A B (6 * d') : ℝ) ^ w733392.w456038 ≤
      72 * (d : ℝ) * (w733392.w176945 A B (72 * d) : ℝ) ^ w733392.w456038 :=
    mul_le_mul h1 h3 (pow_nonneg (Nat.cast_nonneg _) _) (by positivity)
  have h5 : 8 * (6 * (d' : ℝ)) * (w733392.w176945 A B (6 * d') : ℝ) ^ w733392.w456038 + C ≤
      8 * (72 * (d : ℝ)) * (w733392.w176945 A B (72 * d) : ℝ) ^ w733392.w456038 + C := by
    nlinarith
  exact pow_le_pow_left₀ (add_nonneg (mul_nonneg (by positivity) (pow_nonneg (Nat.cast_nonneg _) _)) hC) h5 4

theorem w956464 (hr : w804690) (hh : w874325) : w172155 := by
  obtain ⟨C, w819175, hC⟩ := hh
  refine ⟨C, w819175, ?_⟩
  intro A B hA hU F hF x hx w672386
  obtain ⟨τ, a0, w277002, c0, ha0, w190203, rfl⟩ := w672386
  obtain ⟨a, b, c, ha, hp, hq⟩ := w090716 (τ : ℂ) a0 w277002 c0 ha0 w190203
  have hτ : (τ : ℂ) ∈ v017302 := τ.im_pos
  have w123259 : w478872 (τ : ℂ) ∈ F := by rw [w018188]; exact hx
  obtain ⟨F', w528654, w160714, w795580, hj, r, w461320, w367731⟩ := hr F hF τ a b c hτ ha hp hq w123259
  have w288061 : (a : ℂ) * τ ∈ v017302 := by
    show 0 < ((a : ℂ) * τ).im
    have : ((a : ℂ) * (τ : ℂ)).im = (a : ℝ) * (τ : ℂ).im := by simp
    rw [this]
    exact mul_pos (by exact_mod_cast ha) τ.im_pos
  have hq' : ((a : ℂ) * τ) ^ 2 + (b : ℂ) * ((a : ℂ) * τ) + ((a * c : ℤ) : ℂ) = 0 := by
    push_cast
    linear_combination (a : ℂ) * hq
  have hD : b ^ 2 - 4 * (a * c) = b ^ 2 - 4 * a * c := by ring
  have hsq : ∃ r ∈ F', r ^ 2 = ((b ^ 2 - 4 * (a * c) : ℤ) : ℂ) := ⟨r, w461320, by rw [w367731, hD]⟩
  have w700477 := hC A B hA hU F' w160714 ((a : ℂ) * τ) b (a * c) w288061 hq' hj hsq
  rw [hD] at w700477
  set κ : ℤ := (3 - b) / 2 with hκ
  have hκ' : 2 * κ + b = 2 ∨ 2 * κ + b = 3 := by omega
  obtain ⟨hM, hP, hlo, hhi⟩ := w099071.J.w492081.2.2.2.1 τ a b c κ hτ ha.ne' hq hp hκ'
  have hrel := w099071.J.w492081.2.1.1 (w099071.J.w827608 a b c κ) τ τ hτ hM
  rw [w099071.J.w451247.w982816 hP] at hrel
  simp only [Nat.cast_one, one_pow, Int.ediv_one] at hrel
  rw [w018188] at hrel
  set g := (w099071.J.w827608 a b c κ).det with hg
  have h2 : (2 : ℝ) ≤ (g : ℝ) := le_trans (le_max_left _ _) hlo
  have h2' : 2 ≤ g := by exact_mod_cast h2
  refine ⟨g.toNat, by omega, ?_, hrel⟩
  have w469849 : ((g.toNat : ℕ) : ℝ) = (g : ℝ) := by
    have : ((g.toNat : ℕ) : ℤ) = g := Int.toNat_of_nonneg (by omega)
    exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) this
  rw [w469849]
  have w168975 : (g : ℝ) ≤ ((|b ^ 2 - 4 * a * c| : ℤ) : ℝ) := by exact_mod_cast hhi
  exact le_trans w168975 (le_trans w700477 (w214810 (by linarith) B w795580 w819175))

end

end w099071.G.w688363

namespace w099071.G

theorem w404140 (hr : w804690) (hh : w874325) : w172155 := w688363.w956464 hr hh

end w099071.G
