import Mathlib
import P.M34023
import P.M16059

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w510821

namespace w811531

open w160848

theorem lift {y k k' a : ℕ} (ha : a ≤ w731930 k y) (h : k ≤ k') : a ≤ w731930 k' y :=
  ha.trans (w249048 h y)

theorem v904578 {y k a b : ℕ} (hy : w524132 y) (ha : a ≤ w731930 k y) (hb : b ≤ w731930 k y) : a * b ≤ w731930 (k + 1) y :=
  up hy (c := 2) (by norm_num) (by rw [sq]; exact Nat.mul_le_mul ha hb)

theorem v707039 {y k a b : ℕ} (hy : w524132 y) (ha : a ≤ w731930 k y) (hb : b ≤ w731930 k y) : a + b ≤ w731930 (k + 1) y := by
  have ht : 65536 ≤ w731930 k y := hy.w731930 k
  refine up hy (c := 2) (by norm_num) ?_
  nlinarith

theorem v049081 {y k a b : ℕ} (hy : w524132 y) (ha : a ≤ w731930 k y) (hb : b ≤ w731930 k y) : a ^ b ≤ w731930 (k + 2) y :=
  w699019 hy (c := 1) (by norm_num) (ha.trans (w841302 k y)) (by rw [pow_one]; exact hb)

theorem small {y c : ℕ} (hy : w524132 y) (hc : c ≤ 65536) (k : ℕ) : c ≤ w731930 k y :=
  le_trans (le_trans hc hy) (w765902 k y)

theorem w002612 {y B : ℕ} (hy : w524132 y) (hB : B ≤ y) : w927159 B ≤ w731930 2 y := by
  have h1 : 10 ^ 58 ≤ w731930 1 y := by
    rw [w835149, w279171]
    calc (10 : ℕ) ^ 58 ≤ 2 ^ 200 := by norm_num
      _ ≤ 2 ^ y := Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hy)
  have h2 : B + 4 ≤ w731930 1 y := v707039 hy hB (small hy (by norm_num) 0)
  unfold w927159
  exact v904578 hy h1 h2

theorem w302203 (n h : ℕ) : Monotone (v885041 n h) := fun a b hab => by
  unfold v885041; exact w566885 _ (by omega)

theorem w420102 (n h : ℕ) (x : ℕ) : x ≤ v885041 n h x := by
  unfold v885041; exact le_trans (by omega) (w765902 _ _)

theorem w887542 {ν : ℕ → ℕ} (hν : Monotone ν) (A B D n : ℕ) : Monotone (w319538 ν A B D n) := fun a b hab => by
  unfold w319538
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (hν (Nat.pow_le_pow_left hab _))) _

theorem w765455 {n A B D y : ℕ} (hy : w524132 y) (hn : n + 10 ≤ y) (hA : A ≤ y) (hB : B ≤ y) (hD : D ≤ y) :
    w319538 (v885041 n (4 * w927159 B)) A B D n y ≤ w731930 (4 * n + 33) y := by
  have h0 : ∀ c, c ≤ 65536 → ∀ k, c ≤ w731930 k y := fun c hc k => small hy hc k
  have hy0 : ∀ k, y ≤ w731930 k y := fun k => w765902 k y
  have hk := w002612 hy hB
  have h1 : ex n ≤ w731930 3 y := by unfold ex; exact w566885 3 (by omega)
  have h2 : n + 1 ≤ w731930 3 y := le_trans (by omega) (hy0 3)
  have hE : ex n ^ (n + 1) ≤ w731930 5 y := v049081 hy h1 h2
  have hz : y ^ ex n ^ (n + 1) ≤ w731930 7 y := v049081 hy (hy0 5) hE
  have w350689 : 8 * y ^ ex n ^ (n + 1) ≤ w731930 8 y := v904578 hy (h0 8 (by norm_num) 7) hz
  have w158765 : 4 * w927159 B ≤ w731930 8 y := lift (v904578 hy (h0 4 (by norm_num) 2) hk) (by norm_num)
  have w773225 : 6 * n ≤ w731930 9 y := lift (v904578 hy (h0 6 (by norm_num) 0) (by rw [w279171]; omega)) (by norm_num)
  have w379370 : 8 * y ^ ex n ^ (n + 1) + 4 * w927159 B + 6 * n + 16 ≤ w731930 11 y :=
    v707039 hy (v707039 hy (v707039 hy w350689 w158765) w773225) (h0 16 (by norm_num) 10)
  have w247376 : v885041 n (4 * w927159 B) (y ^ ex n ^ (n + 1)) ≤ w731930 (4 * n + 30) y := by
    unfold v885041
    calc w731930 (4 * n + 19) (8 * y ^ ex n ^ (n + 1) + 4 * w927159 B + 6 * n + 16)
        ≤ w731930 (4 * n + 19) (w731930 11 y) := w566885 _ w379370
      _ = w731930 (4 * n + 30) y := by rw [w506559]
  have hAD : 4 * A * D ≤ w731930 (4 * n + 30) y :=
    lift (v904578 hy (v904578 hy (h0 4 (by norm_num) 0) hA) (le_trans hD (hy0 1))) (by omega)
  have hV : 4 * A * D * v885041 n (4 * w927159 B) (y ^ ex n ^ (n + 1)) ≤ w731930 (4 * n + 31) y := v904578 hy hAD w247376
  have h2p : 2 ^ (n + 10) ≤ w731930 2 y := by
    refine le_trans ?_ (w841302 1 y)
    rw [w835149, w279171]; exact Nat.pow_le_pow_right (by norm_num) hn
  have hex : w927159 B * 2 ^ (n + 10) ≤ w731930 (4 * n + 31) y := lift (v904578 hy hk h2p) (by omega)
  have := v049081 hy hV hex
  unfold w319538
  simpa [show 4 * n + 31 + 2 = 4 * n + 33 by omega] using this

theorem w011130 {f : ℕ → ℕ} (hf : Monotone f) {M c : ℕ} (hM : ∀ y, M ≤ y → f y ≤ w731930 c y) :
    ∀ j, f^[j] M ≤ w731930 (j * c) M
  | 0 => by rw [Function.iterate_zero_apply, Nat.zero_mul, w279171]
  | j + 1 => by
    rw [Function.iterate_succ_apply']
    calc f (f^[j] M) ≤ f (w731930 (j * c) M) := hf (w011130 hf hM j)
      _ ≤ w731930 c (w731930 (j * c) M) := hM _ (w765902 _ _)
      _ = w731930 ((j + 1) * c) M := by rw [w506559]; congr 1; ring

theorem w160065 {n : ℕ} {K : Set ℂ} {δ δ' : ℕ} {p : Ideal (MvPolynomial (Fin n) ℂ)} (h : w350593 K δ p)
    (hδ : δ ≤ δ') : w350593 K δ' p := by
  unfold w350593 at h ⊢
  have hp : p.radical = p := by
    conv_lhs => rw [h]
    rw [Ideal.radical_idem]; exact h.symm
  apply le_antisymm
  · calc p = _ := h
      _ ≤ (Ideal.span {F | F ∈ p ∧ F.totalDegree ≤ δ' ∧ ∀ m, F.coeff m ∈ K}).radical :=
        Ideal.radical_mono (Ideal.span_mono fun F (hF : F ∈ p ∧ F.totalDegree ≤ δ ∧ ∀ m, F.coeff m ∈ K) =>
          (⟨hF.1, hF.2.1.trans hδ, hF.2.2⟩ : F ∈ p ∧ F.totalDegree ≤ δ' ∧ ∀ m, F.coeff m ∈ K))
  · calc (Ideal.span {F | F ∈ p ∧ F.totalDegree ≤ δ' ∧ ∀ m, F.coeff m ∈ K}).radical ≤ p.radical :=
        Ideal.radical_mono (Ideal.span_le.2 fun F (hF : F ∈ p ∧ F.totalDegree ≤ δ' ∧ ∀ m, F.coeff m ∈ K) => hF.1)
      _ = p := hp

theorem w247473 {n : ℕ} {K : Set ℂ} {ω ω' : ℕ} {p : Ideal (MvPolynomial (Fin n) ℂ)} (h : w133511 K ω p)
    (hω : ω ≤ ω') : w133511 K ω' p := by
  unfold w133511 at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2.trans hω, fun q hq => ?_⟩
  obtain ⟨a, b, c⟩ := h3 q hq
  refine ⟨fun S hS => ?_, fun i x hx w573381 => ?_, fun i k N h1 h2 => (c i k N h1 h2).trans hω⟩
  · unfold w239815 at a
    obtain ⟨G, hG, h0, hd, w573381, hc⟩ := a S hS
    exact ⟨G, hG, h0, hd.trans hω, w573381, hc⟩
  · have hb := b i x hx w573381
    unfold w843272 at hb ⊢
    obtain ⟨τ, a', b', c', e1, e2, w694113, w033666⟩ := hb
    exact ⟨τ, a', b', c', e1, e2, w694113, w033666.trans (by exact_mod_cast hω)⟩

end w811531

open w160848 w811531

theorem w217179 : w101355 → w577461 → w385621 := by
  intro w683248 w808703 A B hA habc n δ D r t K₀ p ht hfd hfr w469651
  have hFG : v715206 D (K₀.restrictScalars ℚ) := ⟨r, t, K₀, ht, hfd, hfr, rfl⟩
  have hk : 1 ≤ w927159 B := Nat.succ_le_of_lt (by unfold w927159; positivity)
  have hyp : v724991 A B (v885041 n (4 * w927159 B)) n :=
    ⟨hA, habc, w302203 n _, w420102 n _, w683248 n _ (by omega)⟩
  have w889936 : w350593 ((K₀.restrictScalars ℚ : IntermediateField ℚ ℂ) : Set ℂ)
      (n + δ + A + B + D + 65536) p := w160065 w469651 (by omega)
  have hf := w808703 A B (v885041 n (4 * w927159 B)) n (n + δ + A + B + D + 65536) D (K₀.restrictScalars ℚ) p hyp hFG
    (by omega) (by omega) w889936
  refine w247473 hf ?_
  have w306891 : (2 : ℕ) ^ 16 = 65536 := by norm_num
  unfold w131897
  rw [w306891]
  calc (w319538 (v885041 n (4 * w927159 B)) A B D n)^[n + 2] (n + δ + A + B + D + 65536)
      ≤ w731930 ((n + 2) * (4 * n + 33)) (n + δ + A + B + D + 65536) :=
        w011130 (w887542 (w302203 n _) A B D n)
          (fun y hy => w765455 (show w524132 y from le_trans (by omega) hy) (by omega) (by omega) (by omega)
            (by omega)) (n + 2)
    _ ≤ w731930 ((n + 3) * (4 * n + 40)) (n + δ + A + B + D + 65536) := w249048 (by nlinarith) _

end w510821
