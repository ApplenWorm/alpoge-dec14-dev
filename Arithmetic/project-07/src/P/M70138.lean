module
public import P.M54810
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

namespace w862880

private lemma w423042 {p : ℕ} (r : ZMod p) (s : Finset ℕ) (n : ℕ)
    (hs : ∀ y ∈ s, n ≤ y ∧ y < n + p ∧ (y : ZMod p) = r) : s.card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  obtain ⟨w350689, w158765, w773225⟩ := hs a ha
  obtain ⟨hb1, hb2, w924906⟩ := hs b hb
  have hab : a ≡ b [MOD p] := (ZMod.natCast_eq_natCast_iff a b p).1 (w773225.trans w924906.symm)
  apply hab.eq_of_abs_lt
  rw [abs_sub_lt_iff]
  constructor <;> omega

private lemma w100980 {k c : ℕ} (hc : 0 < c) (hk : 2 * k ≤ c) :
    2 * (k : ℝ) / c ≤ Real.sin (Real.pi * k / c) := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hk' : 2 * (k : ℝ) ≤ c := by exact_mod_cast hk
  have hx : Real.pi * k / c ≤ Real.pi / 2 := by
    rw [div_le_iff₀ hc']
    nlinarith [Real.pi_pos]
  have h := Real.mul_le_sin (by positivity) hx
  calc 2 * (k : ℝ) / c = 2 / Real.pi * (Real.pi * k / c) := by
        field_simp
    _ ≤ Real.sin (Real.pi * k / c) := h

private lemma w057073 {m c : ℕ} (hc : 0 < c) (hm : m ≤ c) :
    2 * ((min m (c - m) : ℕ) : ℝ) / c ≤ Real.sin (Real.pi * m / c) := by
  rcases le_total m (c - m) with h | h
  · rw [min_eq_left h]
    exact w100980 hc (by omega)
  · rw [min_eq_right h]
    have hc' : (c : ℝ) ≠ 0 := by positivity
    have heq : Real.pi * m / c = Real.pi - Real.pi * ((c - m : ℕ) : ℝ) / c := by
      rw [Nat.cast_sub hm]
      field_simp
      ring
    rw [heq, Real.sin_pi_sub]
    exact w100980 hc (by omega)


noncomputable def w436530 (p c : ℕ) [NeZero c] (r : ZMod p) (h : ZMod c) : ℂ :=
  (c : ℂ)⁻¹ * ∑ x ∈ (Finset.range c).filter (fun x : ℕ => (x : ZMod p) = r),
    ZMod.stdAddChar (-(h * (x : ZMod c)))

theorem w036208 (p c : ℕ) [NeZero c] (r : ZMod p) :
    w436530 p c r 0 = (((Finset.range c).filter fun x : ℕ => (x : ZMod p) = r).card : ℂ) / c := by
  unfold w436530
  simp only [zero_mul, neg_zero, AddChar.map_zero_eq_one, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [inv_mul_eq_div]

theorem w452945 {p : ℕ} (hp : 0 < p) (c : ℕ) (r : ZMod p) :
    c ≤ p * (((Finset.range c).filter fun x : ℕ => (x : ZMod p) = r).card + 1) := by
  have hinj : Function.Injective fun t : ℕ => p * t + r.val := by
    intro a b hab
    simpa [hp.ne'] using hab
  have hsub : (Finset.range (c / p)).map ⟨fun t : ℕ => p * t + r.val, hinj⟩ ⊆
      (Finset.range c).filter fun x : ℕ => (x : ZMod p) = r := by
    have : NeZero p := ⟨hp.ne'⟩
    intro y hy
    simp only [Finset.mem_map, Finset.mem_range] at hy
    obtain ⟨t, ht, rfl⟩ := hy
    simp only [Finset.mem_filter, Finset.mem_range, Function.Embedding.coeFn_mk]
    refine ⟨?_, by simp⟩
    have hr : r.val < p := ZMod.val_lt r
    have h1 : p * (t + 1) ≤ p * (c / p) := Nat.mul_le_mul_left p ht
    have h2 : p * (c / p) ≤ c := Nat.mul_div_le c p
    nlinarith
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_map, Finset.card_range] at hcard
  have hlt : c < p * (c / p + 1) := Nat.lt_mul_div_succ c hp
  have := Nat.mul_le_mul_left p (Nat.add_le_add_right hcard 1)
  omega

theorem w052232 (p c : ℕ) [NeZero c] (r : ZMod p) (h : ZMod c) :
    ‖w436530 p c r h‖ ≤ 1 := by
  unfold w436530
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hc : (0 : ℝ) < c := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne c)
  rw [inv_mul_le_iff₀ hc, mul_one]
  refine (norm_sum_le _ _).trans ?_
  have w220495 : ∀ x : ℕ, ‖(ZMod.stdAddChar (-(h * (x : ZMod c))) : ℂ)‖ = 1 := fun x => by
    simp [ZMod.stdAddChar_apply]
  simp only [w220495, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_range c).le

theorem w081935 {p c : ℕ} [NeZero c] (r : ZMod p) {h : ZMod c}
    (hh : h * (p : ZMod c) ≠ 0) :
    ‖w436530 p c r h‖ *
      (2 * ((min (h * (p : ZMod c)).val (c - (h * (p : ZMod c)).val) : ℕ) : ℝ)) ≤ 1 := by
  have hp : p ≠ 0 := by
    rintro rfl
    exact hh (by simp)
  set w := h * (p : ZMod c) with hw
  have hc : 0 < c := Nat.pos_of_ne_zero (NeZero.ne c)
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  set A := (Finset.range c).filter fun x : ℕ => (x : ZMod p) = r with hA
  set S := ∑ x ∈ A, (ZMod.stdAddChar (-(h * (x : ZMod c))) : ℂ) with hS
  set B := A.map (addRightEmbedding p) with hB
  have w220495 : ∀ y : ZMod c, ‖(ZMod.stdAddChar y : ℂ)‖ = 1 := fun y => by
    simp [ZMod.stdAddChar_apply]
  have w980654 : ∀ s : Finset ℕ, ‖∑ y ∈ s, (ZMod.stdAddChar (-(h * (y : ZMod c))) : ℂ)‖ ≤ s.card :=
    fun s => (norm_sum_le _ _).trans (by simp [w220495])
  have w055033 : (ZMod.stdAddChar (-w) : ℂ) * S = ∑ y ∈ B, ZMod.stdAddChar (-(h * (y : ZMod c))) := by
    rw [hB, Finset.sum_map, hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← AddChar.map_add_eq_mul]
    congr 1
    simp only [addRightEmbedding_apply, Nat.cast_add, hw]
    ring
  have hBA : (B \ A).card ≤ 1 := by
    refine w423042 r (B \ A) c fun y hy => ?_
    simp only [hB, hA, Finset.mem_sdiff, Finset.mem_map, Finset.mem_filter, Finset.mem_range,
      addRightEmbedding_apply, not_and] at hy
    obtain ⟨⟨x, ⟨hxc, hxr⟩, rfl⟩, hy⟩ := hy
    have hr : ((x + p : ℕ) : ZMod p) = r := by simp [hxr]
    exact ⟨by by_contra hlt; exact hy (by omega) hr, by omega, hr⟩
  have hAB : (A \ B).card ≤ 1 := by
    refine w423042 r (A \ B) 0 fun y hy => ?_
    simp only [hB, hA, Finset.mem_sdiff, Finset.mem_map, Finset.mem_filter, Finset.mem_range,
      addRightEmbedding_apply, not_exists, not_and] at hy
    obtain ⟨⟨hyc, hyr⟩, hy⟩ := hy
    refine ⟨Nat.zero_le y, ?_, hyr⟩
    by_contra hle
    refine hy (y - p) ⟨by omega, ?_⟩ (by omega)
    rw [← hyr, ← Nat.sub_add_cancel (by omega : p ≤ y), Nat.cast_add]
    simp
  have key : ‖(ZMod.stdAddChar (-w) : ℂ) - 1‖ * ‖S‖ ≤ 2 := by
    rw [← norm_mul, sub_one_mul, w055033, ← Finset.sum_sdiff_sub_sum_sdiff]
    refine (norm_sub_le _ _).trans ?_
    have h1 : ((B \ A).card : ℝ) ≤ 1 := by exact_mod_cast hBA
    have h2 : ((A \ B).card : ℝ) ≤ 1 := by exact_mod_cast hAB
    linarith [w980654 (B \ A), w980654 (A \ B)]
  have w800715 : 4 * ((min w.val (c - w.val) : ℕ) : ℝ) / c ≤ ‖(ZMod.stdAddChar (-w) : ℂ) - 1‖ := by
    have hneg : (ZMod.stdAddChar (-w) : ℂ) - 1 =
        ZMod.stdAddChar (-w) * (1 - ZMod.stdAddChar w) := by
      rw [mul_sub, mul_one, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
    have w354342 : (ZMod.stdAddChar w : ℂ) =
        Complex.exp (Complex.I * ((2 * Real.pi * w.val / c : ℝ) : ℂ)) := by
      rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
      push_cast
      ring_nf
    rw [hneg, norm_mul, w220495, one_mul, norm_sub_rev, w354342, Complex.norm_exp_I_mul_ofReal_sub_one,
      Real.norm_eq_abs]
    have w841675 := w057073 hc (ZMod.val_lt w).le
    have w379370 : 2 * Real.pi * (w.val : ℝ) / c / 2 = Real.pi * w.val / c := by ring
    rw [w379370]
    have hpos : 0 ≤ 2 * ((min w.val (c - w.val) : ℕ) : ℝ) / c := by positivity
    rw [abs_of_nonneg (by linarith)]
    have h4 : 4 * ((min w.val (c - w.val) : ℕ) : ℝ) / c =
        2 * (2 * ((min w.val (c - w.val) : ℕ) : ℝ) / c) := by ring
    linarith
  unfold w436530
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hSn := mul_le_mul_of_nonneg_left w800715 (norm_nonneg S)
  have w471838 : (c : ℝ)⁻¹ * ‖S‖ * (2 * ((min w.val (c - w.val) : ℕ) : ℝ)) =
      ‖S‖ * (4 * ((min w.val (c - w.val) : ℕ) : ℝ) / c) / 2 := by
    field_simp
    ring
  rw [w471838]
  nlinarith [key]

end w862880
