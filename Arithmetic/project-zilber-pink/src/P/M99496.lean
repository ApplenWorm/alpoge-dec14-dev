module
public import P.M94055
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Algebra.Order.Round
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity

@[expose] public section

open Complex Finset
open scoped Real
open w439130.w966260.Core

namespace w439130.w966260.v973028

variable {ι : Type} [Fintype ι] {Λ : AddSubgroup (ι → ℤ)} {U B : ℕ}

open scoped Classical in
noncomputable def w488119 (Λ : AddSubgroup (ι → ℤ)) (U : ℕ) : Finset (ι → ℤ) :=
  (Fintype.piFinset fun _ : ι => Finset.Ico (0 : ℤ) U).filter (· ∈ Λ)

theorem w094646 {v : ι → ℤ} :
    v ∈ w488119 Λ U ↔ (∀ i, 0 ≤ v i ∧ v i < U) ∧ v ∈ Λ := by
  classical
  simp [w488119, Fintype.mem_piFinset]

def w698263 (U : ℕ) (w v : ι → ℤ) : ι → ℤ := fun i => (v i + w i) % U

omit [Fintype ι] in
theorem w295094 (U : ℕ) (w v : ι → ℤ) :
    w698263 U w v = v + w - (U : ℤ) • fun i => (v i + w i) / U := by
  funext i
  simp [w698263, Int.emod_def]

theorem w259996 (hU : 0 < U) (hΛ : ∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ) {w v : ι → ℤ} (hw : w ∈ Λ)
    (w573381 : v ∈ w488119 Λ U) : w698263 U w v ∈ w488119 Λ U := by
  rw [w094646] at w573381 ⊢
  have hU' : (0 : ℤ) < U := by exact_mod_cast hU
  refine ⟨fun i => ⟨Int.emod_nonneg _ hU'.ne', Int.emod_lt_of_pos _ hU'⟩, ?_⟩
  rw [w295094]
  exact Λ.sub_mem (Λ.add_mem w573381.2 hw) (hΛ _)

theorem w783823 {w v : ι → ℤ} (w573381 : v ∈ w488119 Λ U) :
    w698263 U (-w) (w698263 U w v) = v := by
  rw [w094646] at w573381
  funext i
  simp only [w698263, Pi.neg_apply]
  rw [Int.emod_add_emod, add_neg_cancel_right, Int.emod_eq_of_lt (w573381.1 i).1 (w573381.1 i).2]

theorem w416750 {w v : ι → ℤ} (w573381 : v ∈ w488119 Λ U) :
    w698263 U w (w698263 U (-w) v) = v := by
  rw [w094646] at w573381
  funext i
  simp only [w698263, Pi.neg_apply]
  rw [Int.emod_add_emod, neg_add_cancel_right, Int.emod_eq_of_lt (w573381.1 i).1 (w573381.1 i).2]

noncomputable def w774099 (U : ℕ) (n : ℤ) : ℂ := Complex.exp (2 * π * I * n / U)

theorem w724955 (U : ℕ) (a b : ℤ) : w774099 U (a + b) = w774099 U a * w774099 U b := by
  simp only [w774099, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem w026906 (hU : U ≠ 0) (a q : ℤ) : w774099 U (a - U * q) = w774099 U a := by
  have hU' : (U : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hU
  have h : 2 * π * I * ((a - U * q : ℤ) : ℂ) / U = 2 * π * I * a / U + ((-q : ℤ) : ℂ) * (2 * π * I) := by
    push_cast
    field_simp
    ring
  rw [w774099, h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, w774099]

theorem w854303 (hU : U ≠ 0) {m : ℤ} (h : w774099 U m = 1) : (U : ℤ) ∣ m := by
  have hU' : (U : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hU
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
  rw [div_eq_iff hU'] at hn
  have h2 : (2 * π * I) * ((m : ℂ) - n * U) = 0 := by linear_combination hn
  have h3 : (m : ℂ) = n * U := by
    have := (mul_eq_zero.mp h2).resolve_left Complex.two_pi_I_ne_zero
    linear_combination this
  have h4 : m = n * U := by exact_mod_cast h3
  exact ⟨n, by rw [h4, mul_comm]⟩

theorem w614546 (hU : 0 < U) (hΛ : ∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ) (μ w : ι → ℤ)
    (hw : w ∈ Λ) (w953384 : ¬ (U : ℤ) ∣ ∑ i, μ i * w i) :
    ∑ v ∈ w488119 Λ U, w774099 U (∑ i, μ i * v i) = 0 := by
  set S := ∑ v ∈ w488119 Λ U, w774099 U (∑ i, μ i * v i) with hS
  have h1 : ∑ v ∈ w488119 Λ U, w774099 U (∑ i, μ i * w698263 U w v i) = S :=
    Finset.sum_nbij' (w698263 U w) (w698263 U (-w)) (fun v w573381 => w259996 hU hΛ hw w573381)
      (fun v w573381 => w259996 hU hΛ (neg_mem hw) w573381) (fun v w573381 => w783823 w573381)
      (fun v w573381 => w416750 w573381) (fun v _ => rfl)
  have hshift : S = w774099 U (∑ i, μ i * w i) * S := by
    conv_lhs => rw [← h1]
    rw [hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have e : ∑ i, μ i * w698263 U w v i
        = (∑ i, μ i * v i + ∑ i, μ i * w i) - U * ∑ i, μ i * ((v i + w i) / U) := by
      rw [w295094, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e, w026906 hU.ne', w724955, mul_comm]
  have w713276 : w774099 U (∑ i, μ i * w i) ≠ 1 := fun h => w953384 (w854303 hU.ne' h)
  have h0 : (1 - w774099 U (∑ i, μ i * w i)) * S = 0 := by
    rw [sub_mul, one_mul, ← hshift, sub_self]
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr (Ne.symm w713276))

noncomputable def w977007 (U : ℕ) (c : ι → ℝ) (v : ι → ℤ) (i : ι) : ℂ :=
  Complex.exp (↑(2 * π * ((v i : ℝ) / U - c i)) * I)

theorem w236794 (U : ℕ) (c : ι → ℝ) (v μ : ι → ℤ) :
    ∏ i, w977007 U c v i ^ μ i
      = w774099 U (∑ i, μ i * v i) * Complex.exp (-(2 * π * I * ∑ i, (μ i : ℂ) * c i)) := by
  simp only [w977007, ← Complex.exp_int_mul, ← Complex.exp_sum, w774099, ← Complex.exp_add]
  congr 1
  push_cast
  simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem w980201 (hU : 0 < U) (hΛ : ∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ)
    (w637352 : w473657 Λ U B) (c : ι → ℝ) (μ : ι → ℤ) (hμ : ∀ i, |μ i| ≤ B) :
    ∑ v ∈ w488119 Λ U, ∏ i, w977007 U c v i ^ μ i
      = if μ = 0 then ((w488119 Λ U).card : ℂ) else 0 := by
  split_ifs with h
  · subst h
    simp
  · obtain ⟨w, hw, hnd⟩ : ∃ w ∈ Λ, ¬ (U : ℤ) ∣ ∑ i, μ i * w i := by
      by_contra hcon
      push Not at hcon
      exact h (w637352 μ hμ hcon)
    simp only [w236794, ← Finset.sum_mul, w614546 hU hΛ μ w hw hnd, zero_mul]

theorem w762069 {α : Type} (hU : 0 < U) (hΛ : ∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ)
    (w637352 : w473657 Λ U B) (c : ι → ℝ) (T : ι → Finset α) (a : ι → α → ℂ) (d : α → ℤ)
    (hd : ∀ i, ∀ p ∈ T i, |d p| ≤ B) :
    ∑ v ∈ w488119 Λ U, ∏ i, ∑ p ∈ T i, a i p * w977007 U c v i ^ d p
      = (w488119 Λ U).card * ∏ i, ∑ p ∈ T i, if d p = 0 then a i p else 0 := by
  classical
  simp_rw [Finset.prod_univ_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  simp_rw [Finset.prod_mul_distrib]
  rw [← Finset.mul_sum]
  have hx' : ∀ i, |d (x i)| ≤ B := fun i => hd i _ (Fintype.mem_piFinset.mp hx i)
  have h := w980201 hU hΛ w637352 c (fun i => d (x i)) hx'
  rw [h, Finset.prod_ite_zero]
  have hiff : ((fun i => d (x i)) = 0) ↔ ∀ i ∈ Finset.univ, d (x i) = 0 := by
    simp [funext_iff]
  split_ifs with h1 h2 h2
  · ring
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · ring

omit [Fintype ι] in
theorem w986202 (U : ℕ) (c : ι → ℝ) (v : ι → ℤ) (i : ι) :
    (starRingEnd ℂ) (w977007 U c v i) = (w977007 U c v i)⁻¹ := by
  rw [w977007, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
    Complex.exp_neg]

omit [Fintype ι] in
theorem w687218 (U : ℕ) (c : ι → ℝ) (v : ι → ℤ) (i : ι) : w977007 U c v i ≠ 0 :=
  Complex.exp_ne_zero _

def w687682 (p : ℕ × ℕ) : ℤ := p.1 - p.2

theorem w937260 {p : ℕ × ℕ} (hp : p ∈ range B ×ˢ range B) : |w687682 p| ≤ B := by
  simp only [Finset.mem_product, Finset.mem_range] at hp
  simp only [w687682]
  exact abs_le.mpr ⟨by omega, by omega⟩

theorem w499837 {w : ℂ} (hw : (starRingEnd ℂ) w = w⁻¹) (hw0 : w ≠ 0) (B : ℕ) :
    (normSq (∑ k ∈ range B, w ^ k) : ℂ) = ∑ p ∈ range B ×ˢ range B, w ^ w687682 p := by
  rw [← Complex.mul_conj, map_sum, Finset.sum_mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [map_pow, hw, w687682, zpow_sub₀ hw0, zpow_natCast, zpow_natCast, inv_pow, div_eq_mul_inv]

theorem w592660 (B : ℕ) :
    (∑ p ∈ range B ×ˢ range B, if w687682 p = 0 then (1 : ℂ) else 0) = B := by
  rw [Finset.sum_product, Finset.sum_congr rfl (g := fun _ => (1 : ℂ))]
  · simp
  · intro k hk
    simp [w687682, sub_eq_zero, Finset.sum_ite_eq, hk]

def w754792 (B : ℕ) : Finset (ℕ × ℕ) := {(0, 0), (B, 0), (0, B)}

def w789032 (p : ℕ × ℕ) : ℂ := if p = (0, 0) then 2 else -1

theorem w441704 {p : ℕ × ℕ} (hp : p ∈ w754792 B) :
    |w687682 p| ≤ B := by
  simp only [w754792, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl <;> simp [w687682]

theorem w607432 (hB : 0 < B) (w : ℂ) :
    ∑ p ∈ w754792 B, w789032 p * w ^ w687682 p = 2 - w ^ B - w⁻¹ ^ B := by
  have h1 : ((0 : ℕ), (0 : ℕ)) ∉ ({(B, 0), (0, B)} : Finset (ℕ × ℕ)) := by simp [hB.ne]
  have h2 : ((B : ℕ), (0 : ℕ)) ∉ ({(0, B)} : Finset (ℕ × ℕ)) := by simp [hB.ne', hB.ne]
  rw [w754792, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
  simp [w789032, w687682, hB.ne', zpow_neg, zpow_natCast, inv_pow]
  ring

theorem w036313 (hB : 0 < B) :
    (∑ p ∈ w754792 B, if w687682 p = 0 then w789032 p else 0) = 2 := by
  have h1 : ((0 : ℕ), (0 : ℕ)) ∉ ({(B, 0), (0, B)} : Finset (ℕ × ℕ)) := by simp [hB.ne]
  have h2 : ((B : ℕ), (0 : ℕ)) ∉ ({(0, B)} : Finset (ℕ × ℕ)) := by simp [hB.ne', hB.ne]
  rw [w754792, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
  simp [w789032, w687682, hB.ne']

theorem w073116 {w : ℂ} (hw : (starRingEnd ℂ) w = w⁻¹) (hw0 : w ≠ 0) (B : ℕ) :
    ((normSq (∑ k ∈ range B, w ^ k) * normSq (1 - w) : ℝ) : ℂ) = 2 - w ^ B - w⁻¹ ^ B := by
  have h1 : (∑ k ∈ range B, w ^ k) * (1 - w) = 1 - w ^ B := by
    have := geom_sum_mul w B
    linear_combination -this
  have h2 : w ^ B * w⁻¹ ^ B = 1 := by rw [← mul_pow, mul_inv_cancel₀ hw0, one_pow]
  rw [← Complex.normSq_mul, h1, ← Complex.mul_conj, map_sub, map_one, map_pow, hw]
  linear_combination h2

theorem w176852 (hU : 0 < U) (hΛ : ∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ) (w637352 : w473657 Λ U B)
    (c : ι → ℝ) :
    ∑ v ∈ w488119 Λ U, ∏ i, normSq (∑ k ∈ range B, w977007 U c v i ^ k)
      = (w488119 Λ U).card * (B : ℝ) ^ Fintype.card ι := by
  have h := w762069 hU hΛ w637352 c (fun _ => range B ×ˢ range B) (fun _ _ => (1 : ℂ))
    w687682 (fun _ _ hp => w937260 hp)
  simp only [one_mul] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [Complex.ofReal_prod,
    w499837 (w986202 U c _ _) (w687218 U c _ _)]
  rw [h, w592660, Finset.prod_const, Finset.card_univ]
  push_cast
  rfl

theorem w553114 (hU : 0 < U) (hB : 0 < B) (hΛ : ∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ)
    (w637352 : w473657 Λ U B) (c : ι → ℝ) (j : ι) [DecidableEq ι] :
    ∑ v ∈ w488119 Λ U,
        (∏ i, normSq (∑ k ∈ range B, w977007 U c v i ^ k)) * normSq (1 - w977007 U c v j)
      = (w488119 Λ U).card * ∏ i, (if i = j then (2 : ℝ) else B) := by
  let T : ι → Finset (ℕ × ℕ) := fun i => if i = j then w754792 B else range B ×ˢ range B
  let a : ι → ℕ × ℕ → ℂ := fun i p => if i = j then w789032 p else 1
  have hd : ∀ i, ∀ p ∈ T i, |w687682 p| ≤ B := by
    intro i p hp
    by_cases hij : i = j
    · simp only [T, hij, ↓reduceIte] at hp
      exact w441704 hp
    · simp only [T, hij, ↓reduceIte] at hp
      exact w937260 hp
  have h := w762069 hU hΛ w637352 c T a w687682 hd
  have split : ∀ v, (∏ i, normSq (∑ k ∈ range B, w977007 U c v i ^ k)) * normSq (1 - w977007 U c v j)
      = ∏ i, (if i = j then normSq (∑ k ∈ range B, w977007 U c v i ^ k) * normSq (1 - w977007 U c v i)
          else normSq (∑ k ∈ range B, w977007 U c v i ^ k)) := by
    intro v
    have e : ∏ i, (if i = j then normSq (1 - w977007 U c v i) else 1) = normSq (1 - w977007 U c v j) := by
      simp
    rw [← e, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> simp
  have factor : ∀ v i, (((if i = j then normSq (∑ k ∈ range B, w977007 U c v i ^ k) * normSq (1 - w977007 U c v i)
          else normSq (∑ k ∈ range B, w977007 U c v i ^ k)) : ℝ) : ℂ)
        = ∑ p ∈ T i, a i p * w977007 U c v i ^ w687682 p := by
    intro v i
    by_cases hij : i = j
    · simp only [T, a, hij, ↓reduceIte]
      rw [w073116 (w986202 U c _ _) (w687218 U c _ _),
        w607432 hB]
    · simp only [T, a, hij, ↓reduceIte, one_mul]
      exact w499837 (w986202 U c _ _) (w687218 U c _ _) B
  apply Complex.ofReal_injective
  simp_rw [split]
  rw [Complex.ofReal_sum]
  simp_rw [Complex.ofReal_prod, factor]
  rw [h, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hij : i = j
  · simp only [T, a, hij, ↓reduceIte]
    rw [w036313 hB]
    norm_num
  · simp only [T, a, hij, ↓reduceIte]
    rw [w592660]
    norm_num

theorem w626526 (t : ℝ) :
    16 * (t - round t) ^ 2 ≤ normSq (1 - Complex.exp (↑(2 * π * t) * I)) := by
  have hs : |t - round t| ≤ 1 / 2 := abs_sub_round t
  have hnorm : normSq (1 - Complex.exp (↑(2 * π * t) * I)) = 2 - 2 * Real.cos (2 * π * t) := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    linear_combination Real.sin_sq_add_cos_sq (2 * π * t)
  have hcos : Real.cos (2 * π * t) = Real.cos (2 * π * (t - round t)) := by
    have e : 2 * π * t = 2 * π * (t - round t) + ((round t : ℤ) : ℝ) * (2 * π) := by ring
    rw [e, Real.cos_add_int_mul_two_pi]
  have w309689 : Real.cos (2 * π * (t - round t)) = 1 - 2 * Real.sin (π * (t - round t)) ^ 2 := by
    rw [show 2 * π * (t - round t) = 2 * (π * (t - round t)) by ring, Real.cos_two_mul]
    linear_combination 2 * Real.sin_sq_add_cos_sq (π * (t - round t))
  have hsq : Real.sin (π * (t - round t)) ^ 2 = Real.sin (π * |t - round t|) ^ 2 := by
    rcases abs_choice (t - round t) with h | h
    · rw [h]
    · rw [h, mul_neg, Real.sin_neg, neg_sq]
  have w168821 : 2 * |t - round t| ≤ Real.sin (π * |t - round t|) := by
    have h1 := Real.mul_le_sin (x := π * |t - round t|) (by positivity)
      (by nlinarith [Real.pi_pos, abs_nonneg (t - round t)])
    have h2 : 2 / π * (π * |t - round t|) = 2 * |t - round t| := by
      field_simp
    linarith
  have h0 : 0 ≤ 2 * |t - round t| := by positivity
  rw [hnorm, hcos, w309689, hsq]
  nlinarith [mul_le_mul w168821 w168821 h0 (h0.trans w168821), sq_abs (t - round t)]

theorem w702772 {β : Type} (s : Finset β) (P f : β → ℝ) (t : ℝ)
    (hP : ∀ v ∈ s, 0 ≤ P v) (hpos : 0 < ∑ v ∈ s, P v) (h : ∑ v ∈ s, P v * f v ≤ t * ∑ v ∈ s, P v) :
    ∃ v ∈ s, f v ≤ t := by
  by_contra hcon
  push Not at hcon
  obtain ⟨v₀, hv₀, w178193⟩ : ∃ v ∈ s, 0 < P v := by
    by_contra h'
    push Not at h'
    exact absurd hpos (not_lt.mpr (Finset.sum_nonpos h'))
  have hlt : 0 < ∑ v ∈ s, P v * (f v - t) :=
    Finset.sum_pos' (fun v w573381 => mul_nonneg (hP v w573381) (sub_pos.mpr (hcon v w573381)).le)
      ⟨v₀, hv₀, mul_pos w178193 (sub_pos.mpr (hcon v₀ hv₀))⟩
  have e : ∑ v ∈ s, P v * (f v - t) = ∑ v ∈ s, P v * f v - t * ∑ v ∈ s, P v := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  linarith

theorem w416007 [DecidableEq ι] (B : ℝ) (j : ι) :
    B * ∏ i, (if i = j then (2 : ℝ) else B) = 2 * B ^ Fintype.card ι := by
  have e1 : ∏ i, (if i = j then (2 : ℝ) else B) = 2 * ∏ i ∈ Finset.univ.erase j, B := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i => if i = j then (2 : ℝ) else B) (Finset.mem_univ j)]
    congr 1
    · simp
    · exact Finset.prod_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
  have e2 : B ^ Fintype.card ι = B * ∏ i ∈ Finset.univ.erase j, B := by
    rw [Finset.mul_prod_erase Finset.univ (fun _ => B) (Finset.mem_univ j), Finset.prod_const,
      Finset.card_univ]
  rw [e1, e2]
  ring

end w439130.w966260.v973028

theorem w439130.w966260.v973028.w334263 : w439130.w966260.Core.w873464 := by
  intro ι _ Λ U B hU hB hΛ w637352 c
  classical
  have w157310 : 0 < (w488119 Λ U).card :=
    Finset.card_pos.mpr ⟨0, w094646.mpr ⟨fun _ => ⟨le_rfl, by simp only [Pi.zero_apply]; exact_mod_cast hU⟩, Λ.zero_mem⟩⟩
  have w633376 : (0 : ℝ) < B := by exact_mod_cast hB
  have w313145 : (0 : ℝ) < U := by exact_mod_cast hU
  have hA := w176852 (ι := ι) (B := B) hU hΛ w637352 c
  have w883164 : ∑ v ∈ w488119 Λ U, (∏ i, normSq (∑ k ∈ range B, w977007 U c v i ^ k)) *
        ∑ j, normSq (1 - w977007 U c v j)
      = ∑ j : ι, ((w488119 Λ U).card : ℝ) * ∏ i, (if i = j then (2 : ℝ) else B) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => w553114 hU hB hΛ w637352 c j
  have hsum : ∑ v ∈ w488119 Λ U, (∏ i, normSq (∑ k ∈ range B, w977007 U c v i ^ k)) *
        ∑ j, normSq (1 - w977007 U c v j)
      ≤ (2 * Fintype.card ι / B) *
        ∑ v ∈ w488119 Λ U, ∏ i, normSq (∑ k ∈ range B, w977007 U c v i ^ k) := by
    rw [w883164, hA]
    have hmul : (B : ℝ) * ∑ j : ι, ((w488119 Λ U).card : ℝ) * ∏ i, (if i = j then (2 : ℝ) else B)
        = 2 * Fintype.card ι * ((w488119 Λ U).card * (B : ℝ) ^ Fintype.card ι) := by
      rw [Finset.mul_sum, Finset.sum_congr rfl
        (g := fun _ => 2 * ((w488119 Λ U).card : ℝ) * (B : ℝ) ^ Fintype.card ι)
        (fun j _ => by linear_combination ((w488119 Λ U).card : ℝ) * w416007 (B : ℝ) j)]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    apply le_of_eq
    rw [div_mul_eq_mul_div, eq_div_iff w633376.ne']
    linarith [hmul]
  obtain ⟨v, w910205, w573381⟩ := w702772 (w488119 Λ U)
    (fun v => ∏ i, normSq (∑ k ∈ range B, w977007 U c v i ^ k))
    (fun v => ∑ j, normSq (1 - w977007 U c v j)) (2 * Fintype.card ι / B)
    (fun v _ => Finset.prod_nonneg fun i _ => normSq_nonneg _)
    (by rw [hA]; exact mul_pos (by exact_mod_cast w157310) (pow_pos w633376 _)) hsum
  rw [w094646] at w910205
  refine ⟨v - (U : ℤ) • fun i => round ((v i : ℝ) / U - c i), Λ.sub_mem w910205.2 (hΛ _), fun i => ?_⟩
  have hle : normSq (1 - w977007 U c v i) ≤ ∑ j, normSq (1 - w977007 U c v j) :=
    Finset.single_le_sum (f := fun j => normSq (1 - w977007 U c v j)) (fun j _ => normSq_nonneg _)
      (Finset.mem_univ i)
  have w306891 : 16 * ((v i : ℝ) / U - c i - round ((v i : ℝ) / U - c i)) ^ 2 ≤ 2 * Fintype.card ι / B :=
    le_trans (w626526 ((v i : ℝ) / U - c i)) (hle.trans w573381)
  have w860498 : (0 : ℝ) ≤ Fintype.card ι / B := by positivity
  have habs : |2 * ((v i : ℝ) / U - c i - round ((v i : ℝ) / U - c i))| ≤ √(Fintype.card ι / B) := by
    apply Real.abs_le_sqrt
    have e : 2 * (Fintype.card ι : ℝ) / B = 2 * (Fintype.card ι / B) := by ring
    nlinarith
  rw [abs_mul, abs_two] at habs
  calc |((v - (U : ℤ) • fun i => round ((v i : ℝ) / U - c i)) i : ℝ) - U * c i|
      = |(U : ℝ) * ((v i : ℝ) / U - c i - round ((v i : ℝ) / U - c i))| := by
        congr 1
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        push_cast
        field_simp
        ring
    _ = U * |(v i : ℝ) / U - c i - round ((v i : ℝ) / U - c i)| := by
        rw [abs_mul, abs_of_pos w313145]
    _ ≤ U * (√(Fintype.card ι / B) / 2) := by
        gcongr
        linarith

