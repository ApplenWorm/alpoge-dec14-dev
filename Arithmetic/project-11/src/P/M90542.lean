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
  | infty => rfl
  | coe v => rw [w203885, w203885, sub_pow_char_pow, mul_pow, w937601]

theorem w098473 {f : (ZMod p)[X]} (hf : derivative f = 0) : ∃ f₀, f = f₀ ^ p :=
  ⟨contract p f, by rw [← ZMod.expand_card, expand_contract p hf (Fact.out : p.Prime).ne_zero]⟩

theorem w611715 {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : w555703 f g ≠ 0) :
    ∃ (i : ℕ) (f₀ g₀ : (ZMod p)[X]), f = f₀ ^ p ^ i ∧ g = g₀ ^ p ^ i ∧ IsCoprime f₀ g₀ ∧ wronskian f₀ g₀ ≠ 0 := by
  induction hn : w555703 f g using Nat.strong_induction_on generalizing f g with
  | _ n ih =>
    by_cases hW : wronskian f g = 0
    swap
    · exact ⟨0, f, g, by simp, by simp, h, hW⟩
    obtain ⟨hf, hg⟩ := h.wronskian_eq_zero_iff.1 hW
    obtain ⟨f₁, rfl⟩ := w098473 hf
    obtain ⟨g₁, rfl⟩ := w098473 hg
    have hp : 1 < p := (Fact.out : p.Prime).one_lt
    rw [w352805] at hD hn
    have w731726 : w555703 f₁ g₁ ≠ 0 := right_ne_zero_of_mul hD
    have h₁ : IsCoprime f₁ g₁ := (IsCoprime.pow_iff (by omega) (by omega)).1 h
    have hlt : w555703 f₁ g₁ < n := hn ▸ lt_mul_of_one_lt_left (Nat.pos_of_ne_zero w731726) hp
    obtain ⟨i, f₀, g₀, rfl, rfl, h₀, w783065⟩ := ih _ hlt h₁ w731726 rfl
    exact ⟨i + 1, f₀, g₀, by rw [← pow_mul, pow_succ], by rw [← pow_mul, pow_succ], h₀, w783065⟩

theorem w748946 {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : w555703 f g ≠ 0) (i : ℕ)
    (v : OnePoint (ZMod p)) : w698702 v (w555703 (f ^ p ^ i) (g ^ p ^ i)) (w465446 v (f ^ p ^ i) (g ^ p ^ i)) =
      p ^ i * w698702 v (w555703 f g) (w465446 v f g) := by
  rw [w352805, w862118, w978745 fun e => hD (w653478 h e)]

theorem w135340 (a : ℕ) {N : Finset (OnePoint (ZMod p))} (h3 : N.card = 3) {f g : (ZMod p)[X]}
    (h : IsCoprime f g) (hW : wronskian f g ≠ 0) (i : ℕ) :
    (2 * w555703 f g + 1) * w203314 (fun _ => a) N (f ^ p ^ i) (g ^ p ^ i) ≤ 3 * a := by
  have w795580 := w159173 hW
  have hD : w555703 f g ≠ 0 := by omega
  have hq : p ^ i ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hsum := w715205 hW N
  rw [w078253 a N h.pow (by rw [w352805]; exact mul_ne_zero hq hD)]
  simp only [w748946 h hD]
  rw [w352805]
  set D := w555703 f g
  set q := p ^ i
  set o : OnePoint (ZMod p) → ℕ := fun v => w698702 v D (w465446 v f g)
  have w220495 : ∀ v ∈ N, (2 * D + 1 : ℤ) * min (a : ℤ) (2 * (q * o v : ℕ) - a) ≤ a + 2 * D * q * o v := by
    intro v _
    have h₁ := min_le_left (a : ℤ) (2 * (q * o v : ℕ) - a)
    have h₂ := min_le_right (a : ℤ) (2 * (q * o v : ℕ) - a)
    have h₃ := mul_le_mul_of_nonneg_left h₁ (show (0 : ℤ) ≤ D + 1 by positivity)
    have h₄ := mul_le_mul_of_nonneg_left h₂ (show (0 : ℤ) ≤ D by positivity)
    push_cast at h₃ h₄ ⊢
    linarith
  have hs := Finset.sum_le_sum w220495
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, h3, ← Finset.mul_sum] at hs
  have hsum' : (∑ v ∈ N, (o v : ℤ)) ≤ 2 * D + 1 := by
    have : ∑ v ∈ N, o v ≤ 2 * D + 1 := by
      change ∑ v ∈ N, o v + 2 ≤ 2 * D + N.card at hsum
      omega
    exact_mod_cast this
  have h₅ := mul_le_mul_of_nonneg_left hsum' (show (0 : ℤ) ≤ 2 * D * q by positivity)
  simp only [nsmul_eq_mul] at hs
  push_cast at hs ⊢
  linarith

theorem w808225 {k : Type} [Field k] (a : ℕ) {N : Finset (OnePoint k)} (h3 : N.card = 3)
    {f g : k[X]} (h : IsCoprime f g) (hD : w555703 f g ≠ 0) {v : OnePoint k} (w573381 : v ∈ N)
    (ho : w698702 v (w555703 f g) (w465446 v f g) = 0) : w203314 (fun _ => a) N f g ≤ 0 := by
  classical
  rw [w078253 a N h hD, ← Finset.add_sum_erase N _ w573381, ho]
  have w220495 : ∀ w ∈ N.erase v, min (a : ℤ) (2 * w698702 w (w555703 f g) (w465446 w f g) - a) ≤ w555703 f g := by
    intro w _
    have := w222976 h hD w
    omega
  have hs := Finset.sum_le_sum w220495
  rw [Finset.sum_const, Finset.card_erase_of_mem w573381, h3] at hs
  simp only [nsmul_eq_mul] at hs
  push_cast at hs ⊢
  omega

theorem w178488 {k : Type} [Field k] {f : k[X]} {n : ℕ} (h : IsCoprime f (f * X ^ n)) :
    w555703 f (f * X ^ n) = n := by
  have hu : IsUnit f := h.isUnit_of_dvd (dvd_mul_right _ _)
  rw [w555703, natDegree_mul_X_pow _ hu.ne_zero, natDegree_eq_zero_of_isUnit hu]
  simp

theorem w156297 {k : Type} [Field k] (a : ℕ) {N : Finset (OnePoint k)} (h3 : N.card = 3) {f : k[X]}
    {n : ℕ} (hn : n ≠ 0) (h : IsCoprime f (f * X ^ n)) :
    w203314 (fun _ => a) N f (f * X ^ n) ≤ min (3 * a - 2 * n : ℤ) (4 * n - 3 * a) := by
  have := w669598 a N h (by rwa [w178488 h])
  rw [w178488 h, h3] at this
  omega

theorem w473579 (a : ℕ) {N : Finset (OnePoint (ZMod p))} (h3 : N.card = 3) {f g : (ZMod p)[X]}
    (h : IsCoprime f g) :
    5 * w203314 (fun _ => a) N f g ≤ 3 * a ∨ ∃ e, g = f * X ^ p ^ e ∧ 2 * p ^ e < 3 * a ∧ 3 * a < 4 * p ^ e := by
  by_cases hD : w555703 f g = 0
  · have := w680902 a N h hD
    rw [h3] at this
    left
    omega
  by_cases hneg : w203314 (fun _ => a) N f g ≤ 0
  · left
    omega
  obtain ⟨i, f₀, g₀, rfl, rfl, h₀, hW⟩ := w611715 h hD
  have hq : p ^ i ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have w341762 : w555703 f₀ g₀ ≠ 0 := fun e => hD (by rw [w352805, e, mul_zero])
  by_cases h₁ : w555703 f₀ g₀ = 1
  · have hfix : ∀ v ∈ N, w698702 v 1 (w465446 v f₀ g₀) ≠ 0 := fun v w573381 e =>
      hneg (w808225 a h3 h hD w573381 (by rw [w748946 h₀ w341762, h₁, e, mul_zero]))
    obtain rfl := w413018 h₁ h3 hfix
    rw [mul_pow] at h hneg ⊢
    have := w156297 a h3 hq h
    exact Or.inr ⟨i, rfl, by omega, by omega⟩
  · have hb := w135340 a h3 h₀ hW i
    have h₂ : (2 : ℤ) ≤ w555703 f₀ g₀ := by omega
    left
    nlinarith

theorem w551972 (a e : ℕ) (N : Finset (OnePoint (ZMod p))) :
    w203314 (fun _ => a) N 1 (X ^ p ^ e) = N.card * min (a : ℤ) (2 * p ^ e - a) - 2 * p ^ e := by
  have hq : p ^ e ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hX : w555703 (1 : (ZMod p)[X]) X = 1 := by simp [w555703]
  have hD : w555703 (1 : (ZMod p)[X]) (X ^ p ^ e) = p ^ e := by simp [w555703]
  have ho : ∀ v : OnePoint (ZMod p), w698702 v (p ^ e) (w465446 v 1 (X ^ p ^ e)) = p ^ e := by
    intro v
    induction v using OnePoint.rec with
    | infty => simp
    | coe v =>
      rw [w430180, w203885, mul_one, ← w937601 v e, ← sub_pow_char_pow, rootMultiplicity_X_sub_C_pow]
  rw [w078253 a N isCoprime_one_left (by rwa [hD]), hD]
  simp [ho]

theorem w901424 (e : ℕ) : w689577 (1 : (ZMod p)[X]) (X ^ p ^ e) = id := by
  have hD : w555703 (1 : (ZMod p)[X]) (X ^ p ^ e) = p ^ e := by simp [w555703]
  funext s
  induction s using OnePoint.rec with
  | infty => simp [w689577, hD, v455516, coeff_one, (Fact.out : p.Prime).ne_zero]
  | coe v => simp [w689577, v455516, ZMod.pow_card_pow]

end w357961.w080701.w086414
