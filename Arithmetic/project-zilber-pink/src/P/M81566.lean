import P.M20832

open scoped BigOperators
noncomputable section
namespace w439130.w906888.w735106
open NumberField
open w439130.v896959 (w168457)
open w439130.E.w735106 (w582906 w455204 w885182 w927159 w029735 w529005)

private theorem w275035 {n k : ℕ} (hk : 1 ≤ k) : (0 : ℝ) < w582906 n k := by
  unfold w582906
  have : 0 < 4 * (n + 1) * k ^ 2 := by positivity
  exact_mod_cast this

private theorem w502009 {n k : ℕ} (hk : 1 ≤ k) (J : ℝ) :
    w029735 n k * (w885182 k * J) = (1 / (w582906 n k : ℝ) + w455204 k) * J := by
  have hs : (w885182 k : ℝ) ≠ 0 := by
    unfold w885182
    have : 0 < 4 * k := by omega
    exact_mod_cast this.ne'
  unfold w029735
  field_simp

private theorem w597004 {n k q : ℕ} (hk : 1 ≤ k) (hL : 0 < Real.log q) (J : ℝ) :
    J / (w582906 n k : ℝ) ≤ w529005 n k q J * Real.log q := by
  have hr := w275035 (n := n) hk
  have h := Nat.le_ceil (J / ((w582906 n k : ℝ) * Real.log q))
  unfold w529005
  rw [div_le_iff₀ hr]
  rw [div_le_iff₀ (mul_pos hr hL)] at h
  nlinarith

private theorem w582365 {n k q : ℕ} (hk : 1 ≤ k) (hL : 0 < Real.log q) {J : ℝ} (w513829 : 0 < J)
    (hq : Real.log q ≤ w455204 k * J) : w529005 n k q J * Real.log q ≤ (1 / (w582906 n k : ℝ) + w455204 k) * J := by
  have hr := w275035 (n := n) hk
  have h := Nat.ceil_lt_add_one (div_nonneg w513829.le (mul_pos hr hL).le)
  unfold w529005
  have e : J / ((w582906 n k : ℝ) * Real.log q) * Real.log q = 1 / (w582906 n k : ℝ) * J := by
    field_simp
  nlinarith

private theorem w915336 {F : Type} [Field F] [NumberField F] : w168457 (1 : 𝓞 F) = 0 := by
  have h : house (1 : F) = 1 := by simpa using house_pow (1 : F) 0
  simp [w168457, h]

theorem w709340 : w289893 := by
  intro F _ _ ι n s k hn hnk Q' J z u τ q c w513829 hqp hq hz
  have hk : 1 ≤ k := by omega
  have hL : 0 < Real.log q := Real.log_pos (by exact_mod_cast hqp.one_lt)
  have hr := w275035 (n := n) hk
  have w974735 := w582365 (n := n) hk hL w513829 hq
  have w800715 := w597004 (n := n) hk hL J
  have w890153 : (0 : ℝ) ≤ w885182 k * J := by positivity
  have hT := w502009 (n := n) hk J
  refine ⟨fun l => ⟨?_, ?_⟩, ?_, ?_⟩
  · show (w529005 n k q J * w927159 n k τ l : ℕ) * Real.log q ≤ (w927159 n k τ l * w029735 n k) * (w885182 k * J)
    push_cast
    rw [mul_assoc (w927159 n k τ l : ℝ) (w029735 n k), hT]
    have : (0 : ℝ) ≤ w927159 n k τ l := Nat.cast_nonneg _
    nlinarith
  · show (Q' : ℝ) * (w168457 (z l) - ((w529005 n k q J * w927159 n k τ l : ℕ) : ℝ) * Real.log q) ≤ w885182 k * J
    have w528198 : (w582906 n k : ℝ) * τ l ≤ w927159 n k τ l := Nat.le_ceil _
    have h1 : τ l * J ≤ w927159 n k τ l * (J / (w582906 n k : ℝ)) := by
      rw [mul_div_assoc']
      rw [le_div_iff₀ hr]
      nlinarith
    have h2 : (w927159 n k τ l : ℝ) * (J / (w582906 n k : ℝ)) ≤ w927159 n k τ l * (w529005 n k q J * Real.log q) :=
      mul_le_mul_of_nonneg_left w800715 (Nat.cast_nonneg _)
    have hneg : w168457 (z l) - ((w529005 n k q J * w927159 n k τ l : ℕ) : ℝ) * Real.log q ≤ 0 := by
      push_cast
      nlinarith [(hz l).1]
    have : (Q' : ℝ) * (w168457 (z l) - ((w529005 n k q J * w927159 n k τ l : ℕ) : ℝ) * Real.log q) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hneg
    linarith
  · show (w529005 n k q J : ℝ) * Real.log q ≤ w029735 n k * (w885182 k * J)
    rw [hT]
    exact w974735
  · show (Q' : ℝ) * (w168457 (1 : 𝓞 F) - (w529005 n k q J : ℝ) * Real.log q) ≤ w885182 k * J
    rw [w915336]
    have : 0 ≤ (w529005 n k q J : ℝ) * Real.log q := by positivity
    have : (Q' : ℝ) * (0 - (w529005 n k q J : ℝ) * Real.log q) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)
    linarith

end w439130.w906888.w735106
