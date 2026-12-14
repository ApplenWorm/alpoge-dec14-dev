import Mathlib
import P.M81238

set_option autoImplicit false
noncomputable section
namespace w581521.E7
open Matrix Complex ComplexConjugate

theorem w341275 {n : ℕ} (M : w427199 n ℝ) (hM : M.PosDef) (v : Fin n → ℂ) (w573381 : v ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ star v ⬝ᵥ (Complex.ofRealHom.mapMatrix M *ᵥ v) = (t : ℂ) := by
  set a : Fin n → ℝ := fun i => (v i).re with ha
  set b : Fin n → ℝ := fun i => (v i).im with hb
  have hsym : ∀ i j, M j i = M i j := fun i j => by
    have := congrFun (congrFun hM.1 i) j
    simpa [Matrix.conjTranspose_apply] using this
  have e1 : star v ⬝ᵥ (Complex.ofRealHom.mapMatrix M *ᵥ v) =
      ∑ i, ∑ j, star (v i) * ((M i j : ℂ) * v j) := by
    simp [dotProduct, mulVec, Finset.mul_sum, RingHom.mapMatrix_apply]
  have w746878 : ∀ i j, (star (v i) * ((M i j : ℂ) * v j)).re = M i j * (a i * a j + b i * b j) := by
    intro i j; simp [ha, hb, Complex.mul_re, Complex.mul_im]; ring
  have w449529 : ∀ i j, (star (v i) * ((M i j : ℂ) * v j)).im = M i j * (a i * b j - b i * a j) := by
    intro i j; simp [ha, hb, Complex.mul_re, Complex.mul_im]; ring
  have w795422 : a ⬝ᵥ (M *ᵥ a) + b ⬝ᵥ (M *ᵥ b) = ∑ i, ∑ j, M i j * (a i * a j + b i * b j) := by
    simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have w588651 : ∑ i, ∑ j, M i j * (a i * b j - b i * a j) = 0 := by
    have hswap : ∑ i, ∑ j, M i j * (b i * a j) = ∑ i, ∑ j, M i j * (a i * b j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hsym j i]; ring
    simp only [mul_sub, Finset.sum_sub_distrib, hswap, sub_self]
  have hM' := Matrix.posDef_iff_dotProduct_mulVec.1 hM
  have hnn : ∀ w : Fin n → ℝ, 0 ≤ w ⬝ᵥ (M *ᵥ w) := by
    intro w
    by_cases hw : w = 0
    · simp [hw]
    · have := hM'.2 hw
      simpa using this.le
  have hpos : 0 < a ⬝ᵥ (M *ᵥ a) + b ⬝ᵥ (M *ᵥ b) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 w573381
    by_cases hai : a = 0
    · have w521748 : b ≠ 0 := by
        intro hbz
        apply hi
        apply Complex.ext
        · simpa [ha] using congrFun hai i
        · simpa [hb] using congrFun hbz i
      have := hM'.2 w521748
      have h2 := hnn a
      simp only [star_trivial] at this
      linarith
    · have := hM'.2 hai
      have h2 := hnn b
      simp only [star_trivial] at this
      linarith
  refine ⟨_, hpos, ?_⟩
  rw [e1]
  apply Complex.ext
  · rw [Complex.re_sum, Complex.ofReal_re, w795422]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun j _ => w746878 i j
  · rw [Complex.im_sum, Complex.ofReal_im, ← w588651]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.im_sum]
    exact Finset.sum_congr rfl fun j _ => w449529 i j

theorem w186876 : w310641 := by
  intro n L x hx s hK hA hc hfin
  obtain ⟨N, hN, hsN⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
  set A := ad L ℂ (v337716 x) with w948971
  set w322289 : w427199 n ℝ := -(w825663 L ℝ * (1 + (2 : ℝ) • ad L ℝ x ^ 2)) with w469014
  have w669174 : w322289.PosDef := hx.2
  set Q : w427199 n ℂ := Complex.ofRealHom.mapMatrix w322289 with w880091
  have w860707 : Complex.ofRealHom.mapMatrix (w825663 L ℝ) = w825663 L ℂ := by
    ext i j; simp [w825663, RingHom.mapMatrix_apply]
  have hac : Complex.ofRealHom.mapMatrix (ad L ℝ x) = A := by
    ext i j; simp [w948971, ad, v337716, RingHom.mapMatrix_apply, Matrix.sum_apply]
  have hQ : Q = -(w825663 L ℂ * (1 + (A ^ 2 + A ^ 2))) := by
    rw [w880091, w469014, two_smul]
    simp only [map_neg, map_mul, map_add, map_one, map_pow, w860707, hac]
  have hX : Commute s (1 + (A ^ 2 + A ^ 2)) :=
    (Commute.one_right s).add_right ((hA.pow_right 2).add_right (hA.pow_right 2))
  have hinv : sᵀ * Q * s = Q := by
    rw [hQ]
    calc sᵀ * -(w825663 L ℂ * (1 + (A ^ 2 + A ^ 2))) * s
        = -(sᵀ * w825663 L ℂ * ((1 + (A ^ 2 + A ^ 2)) * s)) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -(sᵀ * w825663 L ℂ * (s * (1 + (A ^ 2 + A ^ 2)))) := by rw [hX.eq]
      _ = -((sᵀ * w825663 L ℂ * s) * (1 + (A ^ 2 + A ^ 2))) := by simp only [Matrix.mul_assoc]
      _ = -(w825663 L ℂ * (1 + (A ^ 2 + A ^ 2))) := by rw [hK]
  have w462571 : ∀ k : ℕ, (s ^ k)ᵀ * Q * s ^ k = Q := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Matrix.transpose_mul]
      calc sᵀ * (s ^ k)ᵀ * Q * (s ^ k * s) = sᵀ * ((s ^ k)ᵀ * Q * s ^ k) * s := by
            simp only [Matrix.mul_assoc]
        _ = Q := by rw [ih, hinv]
  set C : w427199 n ℂ →+* w427199 n ℂ := (starRingEnd ℂ).mapMatrix with w517777
  set w582664 : w427199 n ℂ := s.map star with w718680
  have hCs : C s = w582664 := by ext i j; simp [w517777, w718680, RingHom.mapMatrix_apply]
  have w103354 : C Q = Q := by ext i j; simp [w517777, w880091, RingHom.mapMatrix_apply]
  have w364377 : ∀ M : w427199 n ℂ, C Mᵀ = (C M)ᵀ := fun M => by
    ext i j; simp [w517777, RingHom.mapMatrix_apply]
  have w210719 : ∀ k : ℕ, (w582664 ^ k)ᵀ * Q * w582664 ^ k = Q := by
    intro k
    have := congrArg C (w462571 k)
    rwa [map_mul, map_mul, w364377, map_pow, hCs, w103354] at this
  have w684410 : w582664 ^ N = 1 := by rw [← hCs, ← map_pow, hsN, map_one]
  have hcomm : Commute w582664 s := hc.symm
  have he : ∀ k : ℕ, (w582664 ^ k)ᵀ * Q = Q * w582664 ^ (k * (N - 1)) := by
    intro k
    have h1 : w582664 ^ (k * N) = 1 := by rw [mul_comm, pow_mul, w684410, one_pow]
    have h2 : w582664 ^ k * w582664 ^ (k * (N - 1)) = 1 := by
      rw [← pow_add, ← h1]
      congr 1
      obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      ring
    calc (w582664 ^ k)ᵀ * Q = (w582664 ^ k)ᵀ * Q * (w582664 ^ k * w582664 ^ (k * (N - 1))) := by rw [h2, Matrix.mul_one]
      _ = ((w582664 ^ k)ᵀ * Q * w582664 ^ k) * w582664 ^ (k * (N - 1)) := by simp only [Matrix.mul_assoc]
      _ = Q * w582664 ^ (k * (N - 1)) := by rw [w210719]
  set P : w427199 n ℂ := w582664 ^ (N - 1) * s with w799076
  have w248363 : ∀ k : ℕ, P ^ k = w582664 ^ (k * (N - 1)) * s ^ k := by
    intro k
    rw [w799076, ((hcomm.pow_left (N - 1))).mul_pow, ← pow_mul, Nat.mul_comm (N - 1) k]
  have hH : ∀ k : ℕ, (s ^ k)ᴴ * Q * s ^ k = Q * P ^ k := by
    intro k
    have : (s ^ k)ᴴ = (w582664 ^ k)ᵀ := by
      rw [← hCs, ← map_pow]
      ext i j; simp [w517777, RingHom.mapMatrix_apply, Matrix.conjTranspose_apply]
    rw [this, he, w248363, Matrix.mul_assoc]
  have w365541 : ∀ (k : ℕ) (v : Fin n → ℂ),
      star (s ^ k *ᵥ v) ⬝ᵥ (Q *ᵥ (s ^ k *ᵥ v)) = star v ⬝ᵥ (Q *ᵥ (P ^ k *ᵥ v)) := by
    intro k v
    have h1 : star (s ^ k *ᵥ v) ⬝ᵥ (Q *ᵥ (s ^ k *ᵥ v)) = star v ⬝ᵥ (((s ^ k)ᴴ * Q * s ^ k) *ᵥ v) := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [h1, hH, ← Matrix.mulVec_mulVec]
  have hinj : ∀ (k : ℕ) (v : Fin n → ℂ), v ≠ 0 → s ^ k *ᵥ v ≠ 0 := by
    intro k v w573381 h0
    apply w573381
    have h1 : s ^ (N * k - k) * s ^ k = 1 := by
      rw [← pow_add, Nat.sub_add_cancel (Nat.le_mul_of_pos_left k hN), pow_mul, hsN, one_pow]
    rw [← Matrix.one_mulVec v, ← h1, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
  set S : w427199 n ℂ := ∑ k ∈ Finset.range N, P ^ k with w677583
  have w623736 : ∀ v : Fin n → ℂ, S *ᵥ v = 0 → v = 0 := by
    intro v w573381
    by_contra w961853
    have hsum : star v ⬝ᵥ (Q *ᵥ (S *ᵥ v)) =
        ∑ k ∈ Finset.range N, star (s ^ k *ᵥ v) ⬝ᵥ (Q *ᵥ (s ^ k *ᵥ v)) := by
      rw [w677583, Matrix.sum_mulVec, Matrix.mulVec_sum, dotProduct_sum]
      exact Finset.sum_congr rfl fun k _ => (w365541 k v).symm
    rw [w573381, Matrix.mulVec_zero, dotProduct_zero] at hsum
    choose t ht w136205 using fun k => w341275 w322289 w669174 (s ^ k *ᵥ v) (hinj k v w961853)
    have : (0 : ℂ) = ((∑ k ∈ Finset.range N, t k : ℝ) : ℂ) := by
      rw [hsum, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun k _ => w136205 k
    have hpos : 0 < ∑ k ∈ Finset.range N, t k :=
      Finset.sum_pos (fun k _ => ht k) ⟨0, Finset.mem_range.2 hN⟩
    have := congrArg Complex.re this
    simp only [Complex.zero_re, Complex.ofReal_re] at this
    linarith
  have hPN : P ^ N = 1 := by
    rw [w248363, hsN, Matrix.mul_one, pow_mul, w684410, one_pow]
  have w969259 : S * (P - 1) = 0 := by
    rw [w677583, geom_sum_mul, hPN, sub_self]
  have hP1 : P = 1 := by
    have : Matrix.toLin' (P - 1) = 0 := by
      apply LinearMap.ext
      intro w
      rw [Matrix.toLin'_apply, LinearMap.zero_apply]
      apply w623736
      rw [Matrix.mulVec_mulVec, w969259, Matrix.zero_mulVec]
    have h2 : P - 1 = 0 := Matrix.toLin'.injective (by rw [this, map_zero])
    exact sub_eq_zero.1 h2
  have : w582664 * P = w582664 := by rw [hP1, Matrix.mul_one]
  rw [w799076, ← Matrix.mul_assoc, ← pow_succ', Nat.sub_add_cancel hN, w684410, Matrix.one_mul] at this
  exact this.symm

end w581521.E7
