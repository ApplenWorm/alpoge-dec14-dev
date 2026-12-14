module
public import P.M33339

@[expose] public section

namespace w439130.v262029.v131027

open Complex
open scoped UpperHalfPlane

namespace w141018

noncomputable def w937374 (p d c : ℕ) (τ : ℍ) (hp : 0 < p) (hd : 0 < d) : ℍ :=
  ⟨((d : ℂ) * τ + c) / p, by
    have : (((d : ℂ) * τ + c) / p).im = d * τ.im / p := by
      simp [Complex.div_natCast_im]
    rw [this]; exact div_pos (mul_pos (by exact_mod_cast hd) τ.im_pos) (by exact_mod_cast hp)⟩

lemma w731477 (p d c : ℕ) (τ : ℍ) (hp : 0 < p) (hd : 0 < d) :
    (w937374 p d c τ hp hd : ℂ) = ((d : ℂ) * τ + c) / p := rfl

lemma w049952 (p d : ℕ) [Fact p.Prime] (b : ZMod p) (τ : ℍ) (hd : 0 < d) (r : ℕ) :
    cexp (2 * Real.pi * I * w937374 p d b.val τ (Fact.out : p.Prime).pos hd) ^ r =
      ZMod.stdAddChar (b * (r : ZMod p)) * Function.Periodic.qParam p τ ^ (d * r) := by
  have hb : b * (r : ZMod p) = (((b.val * r : ℕ) : ℤ) : ZMod p) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [hb, ZMod.stdAddChar_coe, Function.Periodic.qParam, w731477, ← Complex.exp_nat_mul,
    ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

lemma w636020 (p k d : ℕ) [Fact p.Prime] (b : ZMod p) (τ : ℍ) (hd : 0 < d) :
    (∑' n : ℤ, if (n : ZMod p) = b then (((d : ℂ) * τ + n) ^ k)⁻¹ else 0) =
      ∑' j : ℤ, ((p : ℂ) ^ k)⁻¹ *
        (1 / ((w937374 p d b.val τ (Fact.out : p.Prime).pos hd : ℂ) + j) ^ k) := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hinj : Function.Injective (fun j : ℤ => (b.val : ℤ) + p * j) := by
    intro i j h
    exact mul_left_cancel₀ hp0 (by simpa using h)
  rw [← hinj.tsum_eq]
  · refine tsum_congr fun j => ?_
    have hcast : (((b.val : ℤ) + p * j : ℤ) : ZMod p) = b := by
      push_cast; simp
    simp only [hcast, ↓reduceIte, w731477]
    push_cast
    have e : (d : ℂ) * τ + ((b.val : ℂ) + p * j) = p * (((d : ℂ) * τ + b.val) / p + j) := by
      field_simp; ring
    rw [e, mul_pow, mul_inv, one_div]
  · intro n hn
    have hn' : (n : ZMod p) = b := by
      by_contra h; exact hn (by simp [h])
    have : ((n : ℤ) : ZMod p) = ((b.val : ℤ) : ZMod p) := by simpa using hn'
    obtain ⟨j, hj⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp this.symm
    exact ⟨j, by simp only; linarith⟩

end w141018

open w141018 in
theorem w448660 : w141018 := by
  intro p k d _ b τ hk hd
  set z := w937374 p d b.val τ (Fact.out : p.Prime).pos hd
  have w759487 := EisensteinSeries.qExpansion_identity (k := k - 1) (by omega) z
  rw [show k - 1 + 1 = k by omega] at w759487
  have hs : Summable fun r : ℕ => (r : ℂ) ^ (k - 1) * cexp (2 * Real.pi * I * z) ^ r := by
    simpa using _root_.summable_pow_mul_cexp (k - 1) 1 z
  have h := (hs.hasSum.mul_left ((-2 * Real.pi * I) ^ k / (k - 1).factorial)).mul_left
    (((p : ℂ) ^ k)⁻¹)
  rw [w636020 p k d b τ hd, tsum_mul_left, w759487]
  convert h using 1
  funext r
  rw [w049952 p d b τ hd r]
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  field_simp

end w439130.v262029.v131027
