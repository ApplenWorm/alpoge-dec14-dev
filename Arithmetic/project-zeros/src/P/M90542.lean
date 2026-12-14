module
public import P.M65112

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace w357961.w080701.w086414

variable {p : ℕ} [Fact p.Prime]

theorem w937601 (v : ZMod p) (i : ℕ) : (C v : (ZMod p)[X]) ^ p ^ i = C v := by
  rw [← C_pow, ZMod.pow_card_pow]

theorem w862118 (v : OnePoint (ZMod p)) (f g : (ZMod p)[X]) (i : ℕ) :
    w465446 v (f ^ p ^ i) (g ^ p ^ i) = w465446 v f g ^ p ^ i := by
  induction v using OnePoint.rec with
  | infty => simp
  | coe v => simp [sub_pow_char_pow, mul_pow, w937601]

theorem w098473 {f : (ZMod p)[X]} (hf : derivative f = 0) : ∃ f₀, f = f₀ ^ p :=
  ⟨contract p f, by rw [← ZMod.expand_card, expand_contract p hf (Fact.out : p.Prime).ne_zero]⟩

theorem w611715 {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : w555703 f g ≠ 0) :
    ∃ (i : ℕ) (f₀ g₀ : (ZMod p)[X]), f = f₀ ^ p ^ i ∧ g = g₀ ^ p ^ i ∧ IsCoprime f₀ g₀ ∧ wronskian f₀ g₀ ≠ 0 := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨n, hn⟩ : ∃ n, w555703 f g = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing f g with
  | _ n ih =>
  by_cases hW : wronskian f g = 0
  · obtain ⟨hf, hg⟩ := h.wronskian_eq_zero_iff.1 hW
    obtain ⟨f₁, rfl⟩ := w098473 hf
    obtain ⟨g₁, rfl⟩ := w098473 hg
    rw [w352805] at hD hn
    have w731726 := right_ne_zero_of_mul hD
    have hlt : w555703 f₁ g₁ < n := by
      have := hp.two_le
      have := Nat.pos_of_ne_zero w731726
      rw [← hn]
      nlinarith
    obtain ⟨i, f₀, g₀, rfl, rfl, h₀, w783065⟩ :=
      ih _ hlt ((IsCoprime.pow_iff hp.pos hp.pos).1 h) w731726 rfl
    exact ⟨i + 1, f₀, g₀, by rw [← pow_mul, pow_succ], by rw [← pow_mul, pow_succ], h₀, w783065⟩
  · exact ⟨0, f, g, by simp, by simp, h, hW⟩

theorem w748946 {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : w555703 f g ≠ 0) (i : ℕ)
    (v : OnePoint (ZMod p)) : w698702 v (w555703 (f ^ p ^ i) (g ^ p ^ i)) (w465446 v (f ^ p ^ i) (g ^ p ^ i)) =
      p ^ i * w698702 v (w555703 f g) (w465446 v f g) := by
  rw [w352805, w862118, w978745 fun h0 => hD (w653478 h h0)]

theorem w135340 (a : ℕ) {N : Finset (OnePoint (ZMod p))} (h3 : N.card = 3) {f g : (ZMod p)[X]}
    (h : IsCoprime f g) (hW : wronskian f g ≠ 0) (i : ℕ) :
    (2 * w555703 f g + 1) * w203314 (fun _ => a) N (f ^ p ^ i) (g ^ p ^ i) ≤ 3 * a := by
  have hp := (Fact.out : p.Prime)
  have hD : w555703 f g ≠ 0 := by
    intro h0
    apply hW
    have hf := w498229 f g
    have hg := w478139 f g
    rw [h0, Nat.le_zero] at hf hg
    simp [wronskian, derivative_of_natDegree_zero hf, derivative_of_natDegree_zero hg]
  have w051453 := w715205 hW N
  rw [w078253 a N h.pow (by rw [w352805]; exact mul_ne_zero (pow_ne_zero _ hp.ne_zero) hD)]
  simp_rw [w748946 h hD i, w352805]
  rw [h3] at w051453
  set D := w555703 f g
  have key : ∀ x ∈ N, (2 * (D : ℤ) + 1) * min (a : ℤ) (2 * ↑(p ^ i * w698702 x D (w465446 x f g)) - a)
      ≤ a + 2 * D * ↑(p ^ i * w698702 x D (w465446 x f g)) := by
    intro x _
    generalize ((p ^ i * w698702 x D (w465446 x f g) : ℕ) : ℤ) = y
    have : (0 : ℤ) ≤ D := Nat.cast_nonneg _
    rcases min_cases (a : ℤ) (2 * y - a) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;> nlinarith
  have hsum := Finset.sum_le_sum key
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, h3, ← Finset.mul_sum] at hsum
  have hS : (∑ x ∈ N, ((p ^ i * w698702 x D (w465446 x f g) : ℕ) : ℤ)) ≤ p ^ i * (2 * D + 1) := by
    have : ∑ x ∈ N, p ^ i * w698702 x D (w465446 x f g) ≤ p ^ i * (2 * D + 1) := by
      rw [← Finset.mul_sum]
      exact Nat.mul_le_mul_left _ (by omega)
    exact_mod_cast this
  have w750152 := mul_le_mul_of_nonneg_left hS (show (0 : ℤ) ≤ 2 * D by positivity)
  simp only [nsmul_eq_mul] at hsum
  push_cast at hsum w750152 ⊢
  linarith

theorem w808225 {k : Type} [Field k] (a : ℕ) {N : Finset (OnePoint k)} (h3 : N.card = 3)
    {f g : k[X]} (h : IsCoprime f g) (hD : w555703 f g ≠ 0) {v : OnePoint k} (w573381 : v ∈ N)
    (ho : w698702 v (w555703 f g) (w465446 v f g) = 0) : w203314 (fun _ => a) N f g ≤ 0 := by
  classical
  rw [w078253 a N h hD, ← Finset.add_sum_erase N _ w573381, ho]
  have hle : ∀ w ∈ N.erase v, min (a : ℤ) (2 * w698702 w (w555703 f g) (w465446 w f g) - a) ≤ w555703 f g := by
    intro w _
    have := w222976 h hD w
    omega
  have := Finset.sum_le_card_nsmul _ _ _ hle
  rw [Finset.card_erase_of_mem w573381, h3] at this
  simp at this
  omega

theorem w178488 {k : Type} [Field k] {f : k[X]} {n : ℕ} (h : IsCoprime f (f * X ^ n)) :
    w555703 f (f * X ^ n) = n := by
  have hu : IsUnit f := h.isUnit_of_dvd' dvd_rfl (dvd_mul_right f _)
  rw [w555703, natDegree_mul hu.ne_zero (pow_ne_zero _ X_ne_zero), natDegree_eq_zero_of_isUnit hu,
    natDegree_X_pow]
  simp

theorem w156297 {k : Type} [Field k] (a : ℕ) {N : Finset (OnePoint k)} (h3 : N.card = 3) {f : k[X]}
    {n : ℕ} (hn : n ≠ 0) (h : IsCoprime f (f * X ^ n)) :
    w203314 (fun _ => a) N f (f * X ^ n) ≤ min (3 * a - 2 * n : ℤ) (4 * n - 3 * a) := by
  have hD := w178488 h
  have := w669598 a N h (by rw [hD]; exact hn)
  rw [hD, h3] at this
  push_cast at this
  omega

theorem w473579 (a : ℕ) {N : Finset (OnePoint (ZMod p))} (h3 : N.card = 3) {f g : (ZMod p)[X]}
    (h : IsCoprime f g) :
    5 * w203314 (fun _ => a) N f g ≤ 3 * a ∨ ∃ e, g = f * X ^ p ^ e ∧ 2 * p ^ e < 3 * a ∧ 3 * a < 4 * p ^ e := by
  have hp := (Fact.out : p.Prime)
  by_cases hD : w555703 f g = 0
  · have := w680902 a N h hD
    rw [h3] at this
    left
    push_cast at this
    omega
  obtain ⟨i, f₀, g₀, rfl, rfl, h₀, w783065⟩ := w611715 h hD
  have w341762 : w555703 f₀ g₀ ≠ 0 := by
    rw [w352805] at hD
    exact right_ne_zero_of_mul hD
  have hb := w135340 a h3 h₀ w783065 i
  by_cases h1 : w555703 f₀ g₀ = 1
  · by_cases hz : ∃ v ∈ N, w698702 v (w555703 f₀ g₀) (w465446 v f₀ g₀) = 0
    · obtain ⟨v, w573381, ho⟩ := hz
      have := w808225 a h3 h hD w573381 (by rw [w748946 h₀ w341762, ho, mul_zero])
      left
      omega
    · push Not at hz
      obtain rfl := w413018 h1 h3 fun v w573381 => h1 ▸ hz v w573381
      rw [mul_pow] at h ⊢
      have := w156297 a h3 (pow_ne_zero i hp.ne_zero) h
      by_cases hw : 2 * p ^ i < 3 * a ∧ 3 * a < 4 * p ^ i
      · exact Or.inr ⟨i, rfl, hw⟩
      · left
        generalize p ^ i = q at *
        omega
  · left
    have h2 : (2 : ℤ) ≤ w555703 f₀ g₀ := by omega
    rcases le_or_gt 0 (w203314 (fun _ => a) N (f₀ ^ p ^ i) (g₀ ^ p ^ i)) with hg | hg <;> nlinarith

theorem w551972 (a e : ℕ) (N : Finset (OnePoint (ZMod p))) :
    w203314 (fun _ => a) N 1 (X ^ p ^ e) = N.card * min (a : ℤ) (2 * p ^ e - a) - 2 * p ^ e := by
  have hq : p ^ e ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hD : w555703 (1 : (ZMod p)[X]) (X ^ p ^ e) = p ^ e := by simp [w555703]
  have ho : ∀ v : OnePoint (ZMod p), w698702 v (p ^ e) (w465446 v 1 (X ^ p ^ e)) = p ^ e := by
    intro v
    induction v using OnePoint.rec with
    | infty => simp
    | coe v =>
      rw [w203885, w430180, mul_one, ← w937601 v e, ← sub_pow_char_pow,
        rootMultiplicity_X_sub_C_pow]
  rw [w078253 a N isCoprime_one_left (by rw [hD]; exact hq), hD]
  simp [ho]

theorem w901424 (e : ℕ) : w689577 (1 : (ZMod p)[X]) (X ^ p ^ e) = id := by
  funext s
  induction s using OnePoint.rec with
  | infty => simp [w689577, w555703, v455516, coeff_one, (Fact.out : p.Prime).ne_zero]
  | coe v => simp [w689577, v455516, ZMod.pow_card_pow]

end w357961.w080701.w086414
