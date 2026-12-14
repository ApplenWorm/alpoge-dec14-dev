module
public import Mathlib

@[expose] public section

noncomputable section
namespace w883580
namespace v887503

theorem w042867 {B d d' w234265 w340156 w491114 ex : ℝ} (hB : B ≤ d * (w234265 + w340156) + ex) (hQ : 2 * w234265 ≤ w491114)
    (hd' : 0 ≤ d') : B + w234265 * (2 * d' - d) ≤ d' * w491114 + d * w340156 + ex := by
  nlinarith [mul_le_mul_of_nonneg_left hQ hd']

def w329293 (b q : ℕ) (j : ℕ) : ℕ := (fun x => Nat.sqrt x * b)^[j] q

theorem w722096 (b q : ℕ) : w329293 b q 0 = q := rfl

theorem w610946 (b q j : ℕ) : w329293 b q (j + 1) = Nat.sqrt (w329293 b q j) * b := by
  unfold w329293
  rw [Function.iterate_succ_apply']

theorem w141268 {b q : ℕ} (hb : 1 ≤ b) (hq : 1 ≤ q) (j : ℕ) : 1 ≤ w329293 b q j := by
  induction j with
  | zero => simpa [w722096] using hq
  | succ j ih =>
    rw [w610946]
    have : 1 ≤ Nat.sqrt (w329293 b q j) := Nat.le_sqrt.mpr (by simpa using ih)
    nlinarith

theorem w415341 (x : ℕ) : 2 * Real.log (Nat.sqrt x) ≤ Real.log x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  have hs1 : 1 ≤ Nat.sqrt x := Nat.le_sqrt.mpr (by omega)
  have hs0 : (0 : ℝ) < Nat.sqrt x := by exact_mod_cast hs1
  have hsq : ((Nat.sqrt x : ℝ)) ^ 2 ≤ x := by exact_mod_cast Nat.sqrt_le' x
  calc 2 * Real.log (Nat.sqrt x) = Real.log ((Nat.sqrt x : ℝ) ^ 2) := by
        rw [Real.log_pow]; push_cast; ring
    _ ≤ Real.log x := Real.log_le_log (by positivity) hsq

theorem w017562 {b q : ℕ} (hb : 1 ≤ b) (hq : 1 ≤ q) (j : ℕ) :
    Real.log (w329293 b q (j + 1)) - 2 * Real.log b ≤ (Real.log (w329293 b q j) - 2 * Real.log b) / 2 := by
  rw [w610946]
  have hx1 : 1 ≤ w329293 b q j := w141268 hb hq j
  have hs1 : 1 ≤ Nat.sqrt (w329293 b q j) := Nat.le_sqrt.mpr (by simpa using hx1)
  have hs0 : (0 : ℝ) < Nat.sqrt (w329293 b q j) := by exact_mod_cast hs1
  have w055743 : (0 : ℝ) < b := by exact_mod_cast hb
  have h2 := w415341 (w329293 b q j)
  push_cast
  rw [Real.log_mul hs0.ne' w055743.ne']
  linarith

theorem w039033 {b q : ℕ} (hb : 1 ≤ b) (hq : 1 ≤ q) (j : ℕ) :
    Real.log (w329293 b q j) - 2 * Real.log b ≤ (Real.log q - 2 * Real.log b) / 2 ^ j := by
  induction j with
  | zero => simp [w722096]
  | succ j ih =>
    calc Real.log (w329293 b q (j + 1)) - 2 * Real.log b
        ≤ (Real.log (w329293 b q j) - 2 * Real.log b) / 2 := w017562 hb hq j
      _ ≤ ((Real.log q - 2 * Real.log b) / 2 ^ j) / 2 := by linarith
      _ = (Real.log q - 2 * Real.log b) / 2 ^ (j + 1) := by rw [pow_succ]; field_simp

theorem w445374 {b q N : ℕ} (hb : 1 ≤ b) (hq : 1 ≤ q)
    (h : Real.log q < 2 ^ N * (2 * Real.log b) + 2 * Real.log b) : w329293 b q N < b ^ 4 := by
  have hle := w039033 hb hq N
  have hN : (0 : ℝ) < 2 ^ N := by positivity
  have h1 : (Real.log q - 2 * Real.log b) / 2 ^ N < 2 * Real.log b := by
    rw [div_lt_iff₀ hN]; linarith
  have hlt : Real.log (w329293 b q N) < Real.log ((b : ℝ) ^ 4) := by
    rw [Real.log_pow]; push_cast; linarith
  by_contra hc
  push_neg at hc
  have w604278 : (0 : ℝ) < (b : ℝ) ^ 4 := by positivity
  have : Real.log ((b : ℝ) ^ 4) ≤ Real.log (w329293 b q N) :=
    Real.log_le_log w604278 (by exact_mod_cast hc)
  linarith

theorem w936758 {b q N : ℕ} (hb : 1 ≤ b) (hq : 1 ≤ q)
    (h : Real.log q < 2 ^ N * (2 * Real.log b) + 2 * Real.log b) :
    ∃ i ≤ N, w329293 b q i < b ^ 4 ∧ ∀ j < i, b ^ 4 ≤ w329293 b q j := by
  classical
  have hex : ∃ i, w329293 b q i < b ^ 4 := ⟨N, w445374 hb hq h⟩
  refine ⟨Nat.find hex, Nat.find_min' hex (w445374 hb hq h), Nat.find_spec hex, fun j hj => ?_⟩
  exact not_lt.mp (Nat.find_min hex hj)

theorem w218232 {b q j : ℕ} (h : b ^ 4 ≤ w329293 b q j) : b ^ 3 ≤ w329293 b q (j + 1) := by
  rw [w610946]
  have : b ^ 2 ≤ Nat.sqrt (w329293 b q j) := Nat.le_sqrt.mpr (by nlinarith [h])
  calc b ^ 3 = b ^ 2 * b := by ring
    _ ≤ Nat.sqrt (w329293 b q   j) * b := Nat.mul_le_mul_right b this

end v887503
end w883580
