import P.M26280
import P.M79088
import P.M68046
import P.M80167
import P.M81922
import P.M38573
import P.M66327
import P.M24150
import P.M66782
import P.M47010
import P.M67798

noncomputable section
namespace w439130.w078010
open NumberField Module w439130.V w439130.V.v817492 w439130.w906888 w439130.w906888.w487073 w439130.v274497
open w351061 (ht w647290)

namespace w631774

theorem w488754 {k γ : Type} [Field k] [NumberField k] [Fintype γ] (c : γ → k) : 0 ≤ v319926 c := by
  have h : ∀ i, 0 ≤ ht (c i) := fun i => div_nonneg (Height.zero_le_logHeight₁ (c i)) (Nat.cast_nonneg _)
  unfold v319926
  have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => h i
  linarith

theorem w876906 (hG : w376003) (d n : ℕ) : ∀ s L, 1 ≤ w057651 d n s L
  | 0, L => Nat.one_le_two_pow.trans (hG d _)
  | s + 1, L => by
    rw [w057651]
    have h₁ : 1 ≤ 2 ^ 2 ^ w821661 d n L := Nat.one_le_two_pow
    have h₂ : 1 ≤ (w903182 d L + 1) ^ (d + 1) := Nat.one_le_pow _ _ (Nat.succ_pos _)
    calc 1 = 1 * 1 * 1 := rfl
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) (w876906 hG d n s (L + w694436 d))

theorem w926781 (hS : w155274) (hG : w376003) (hO : w189600) (w512847 : ∀ d, w336088 d (v538031 d 3))
    (hC : w111832) : w864028 := by
  intro k F _ _ _ _ _ d n s
  induction s with
  | zero =>
    intro L x₀ 𝓛 c hd _ _ hs w240261 hst _ _ w513829
    have z := w512847 d k d (2 ^ 2 ^ L) 𝓛 c (w913974 k d x₀) le_rfl w240261 hst hs
    have ch := (hC k F d x₀ hd).1
    have sl := ((hS k).2 (w799444 d n 0 L)).1
    have hc0 := w488754 c
    have : (v538031 d 3 (2 ^ 2 ^ L) : ℝ) * v319926 c ≤
        (w057651 d n 0 L : ℝ) * (v319926 c + w067547 (w799444 d n 0 L) k) := by
      rw [w057651]
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    linarith
  | succ s ih =>
    intro L x₀ 𝓛 c hd h0 h1 hs w240261 hst hL hX w513829
    have w556923 := ((hS k).2 (w799444 d n (s + 1) L)).1
    have m₁ : w067547 (2 ^ w821661 d n L) k ≤ w067547 (w799444 d n (s + 1) L) k :=
      ((hS k).2 _).2.2 _ (by rw [w799444]; exact le_max_left _ _)
    have m₂ : w067547 (w799444 d n s (L + w694436 d)) k ≤ w067547 (w799444 d n (s + 1) L) k :=
      ((hS k).2 _).2.2 _ (by rw [w799444]; exact le_max_right _ _)
    have hc0 := w488754 c
    have A1 : (1 : ℝ) ≤ ((2 ^ 2 ^ w821661 d n L : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
    have w971503 : (1 : ℝ) ≤ (((w903182 d L + 1) ^ (d + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_pow _ _ (Nat.succ_pos _)
    have w459039 : (1 : ℝ) ≤ (w057651 d n s (L + w694436 d) : ℝ) := by
      exact_mod_cast w876906 hG d n s (L + w694436 d)
    rw [w057651, Nat.cast_mul, Nat.cast_mul] at w513829
    set A : ℝ := ((2 ^ 2 ^ w821661 d n L : ℕ) : ℝ)
    set B : ℝ := (((w903182 d L + 1) ^ (d + 1) : ℕ) : ℝ)
    set Fs : ℝ := (w057651 d n s (L + w694436 d) : ℝ)
    set X : ℝ := v319926 c + w067547 (w799444 d n (s + 1) L) k
    have w214124 : 0 ≤ X := by linarith
    have w126738 : 1 ≤ B * Fs := by nlinarith
    have step : A * (v319926 c + w067547 (2 ^ w821661 d n L) k) ≤ ht x₀ :=
      calc A * (v319926 c + w067547 (2 ^ w821661 d n L) k) ≤ A * X :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _ ≤ A * X * (B * Fs) := le_mul_of_one_le_right (mul_nonneg (by linarith) w214124) w126738
        _ = A * B * Fs * X := by ring
        _ ≤ ht x₀ := w513829
    obtain ⟨w172253, c', hs', hsz', hst', hh'⟩ := hO k F d n L s x₀ 𝓛 c hd h0 h1 hs w240261 hst hL hX step
    refine ih (L + w694436 d) x₀ w172253 c' hd h0 h1 hs' hsz' hst' (by omega) hX ?_
    have hb : v319926 c' + w067547 (w799444 d n s (L + w694436 d)) k ≤ B * X := by
      have e : B * X = B * v319926 c + B * w067547 (w799444 d n (s + 1) L) k := by ring
      have : w067547 (w799444 d n (s + 1) L) k ≤ B * w067547 (w799444 d n (s + 1) L) k :=
        le_mul_of_one_le_left (by linarith) w971503
      linarith
    calc Fs * (v319926 c' + w067547 (w799444 d n s (L + w694436 d)) k) ≤ Fs * (B * X) :=
          mul_le_mul_of_nonneg_left hb (by linarith)
      _ = 1 * (B * Fs * X) := by ring
      _ ≤ A * (B * Fs * X) := mul_le_mul_of_nonneg_right A1 (mul_nonneg (mul_nonneg (by linarith) (by linarith)) w214124)
      _ = A * B * Fs * X := by ring
      _ ≤ ht x₀ := w513829

theorem w969211 (hS : w155274) (w920414 : w864028) : w906187 := by
  intro r n k F _ _ _ _ _ hd x h0 h1
  by_contra hlt
  rw [not_le] at hlt
  set D := w057651 r n r (r + n + 2)
  set E := w799444 r n r (r + n + 2)
  have w721173 : 1 ≤ w067547 E k := ((hS k).2 E).1
  have hY : (0 : ℝ) ≤ ((2 * D : ℕ) : ℝ) * w067547 E k := by positivity
  obtain ⟨w647923, w185478⟩ := w749507 F n x _ hY hlt
  obtain ⟨𝓛, c, hs, w653547, hc, w659003⟩ := w974508 k r
  have hsize : 𝓛.v074912 (2 ^ 2 ^ (r + n + 2)) := w054179 _ 0 𝓛 0 _ (Nat.zero_le _) w653547
  refine w920414 k F r n r (r + n + 2) x 𝓛 c hd h0 h1 hs hsize (w659003 _) le_rfl w647923 ?_
  rw [hc]
  push_cast at w185478 ⊢
  have w109557 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  nlinarith

theorem w811752 {d n L L' : ℕ} (h : L ≤ L') : w821661 d n L ≤ w821661 d n L' := by
  unfold w821661 w281435
  gcongr

theorem w726331 (hF : w522788) {r n : ℕ} (hr : 0 < r) :
    2 * w057651 r n r (r + n + 2) ≤ 2 ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2) ∧
      w799444 r n r (r + n + 2) ≤ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2) := by
  have hA := w994579 r n hr
  set A := w821661 r n (r + n + 2 + (r + 1) * w694436 r)
  constructor
  · calc 2 * w057651 r n r (r + n + 2) ≤ 2 * 2 ^ 2 ^ (A + r + 2) := by gcongr; exact hF r n r (r + n + 2)
      _ = 2 ^ (2 ^ (A + r + 2) + 1) := by ring
      _ ≤ 2 ^ 2 ^ (A + r + 3) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.pow_lt_pow_right (by norm_num) (by omega))
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hA)
  · calc w799444 r n r (r + n + 2) ≤ 2 ^ w821661 r n (r + n + 2 + r * w694436 r) := w942959 _ _ _ _
      _ ≤ 2 ^ A := Nat.pow_le_pow_right (by norm_num) (w811752 (by nlinarith))
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)

end w631774

open w631774 in
theorem w113920 : w631774 := by
  intro hS hF hN w512847 hC hD r n k F _ _ _ _ _ hd x h0 h1
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have : Module.Finite k F := Module.Finite.of_restrictScalars_finite ℚ k F
    exact absurd hd (Module.finrank_pos).ne'
  have w642356 := w404645 hF
  have sizes := w590886 hF
  have w920414 := w926781 hS w642356 (w541444 hS hN hD w642356 sizes w054179) w512847 hC
  obtain ⟨hC', hB'⟩ := w726331 (w051541 (w525980 hF) sizes) (n := n) hr
  have h := w969211 hS w920414 r n k F hd x h0 h1
  have l1 := ((hS k).2 (w799444 r n r (r + n + 2))).1
  have w079641 := ((hS k).2 (w799444 r n r (r + n + 2))).2.2 _ hB'
  have c2 : ((2 * w057651 r n r (r + n + 2) : ℕ) : ℝ) ≤
      ((2 ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2) : ℕ) : ℝ) := by exact_mod_cast hC'
  have c0 : (0 : ℝ) ≤ ((2 * w057651 r n r (r + n + 2) : ℕ) : ℝ) := Nat.cast_nonneg _
  have e : w067547 (2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2)) k =
      Real.log |(discr k : ℝ)| / finrank ℚ k + (1 + Real.log (finrank ℚ k)) ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2) := by
    simp only [w067547, w836812]; ring
  refine h.trans ?_
  rw [← e]
  gcongr

end w439130.w078010
