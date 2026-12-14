import P.M47487

set_option autoImplicit false
noncomputable section
open Complex
open Matrix hiding vec
open scoped ComplexOrder

namespace w675311.w776185
namespace w167404
section
variable {A : Type} [Ring A] [Algebra ℂ A]
omit [Algebra ℂ A] in
theorem v015092 {ι : Type} [Fintype ι] {x y t : ι → A} {z : A} (h1 : ∀ k, x k * z + z * x k = 0) (h2 : ∀ k, y k * z + z * y k = t k) :
    (∑ k, x k * y k) * z - z * ∑ k, x k * y k = ∑ k, x k * t k := by
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← h2, ← mul_assoc z, eq_neg_of_add_eq_zero_right (h1 k)]
  noncomm_ring
theorem w411697 {x y z : A} {α β : ℂ} (h1 : x * z + z * x = 0) (h2 : y * z + z * y = 0) : α • (x + β • y) * z + z * α • (x + β • y) = 0 := by
  simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, eq_neg_of_add_eq_zero_left h1, eq_neg_of_add_eq_zero_left h2]
  module
theorem w079901 {x y z : A} {α β : ℂ} (h1 : x * z + z * x = 0) (h2 : y * z + z * y = 0) : α • (x - β • y) * z + z * α • (x - β • y) = 0 := by
  simp only [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, eq_neg_of_add_eq_zero_left h1, eq_neg_of_add_eq_zero_left h2]
  module
theorem w169351 (pl : w580170) {n : ℕ} {T N P Q a b : A} (hT : T = N - P - Q) (w779923 : w409929 n T) (h1 : w654877 N a 1) (h2 : w654877 N b 1) (p1 : P * a - a * P = 0)
    (w087246 : Q * a - a * Q = b) (p2 : P * b - b * P = a) (w105579 : Q * b - b * Q = 0) : v458770 n T * a = b * v458770 n T ∧ v458770 n T * b = a * v458770 n T := by
  rw [w654877, one_smul] at h1 h2
  have e1 := ((pl A n T).1 T (a + b) (by rw [hT]; linear_combination (norm := noncomm_ring) h1 + h2 - p1 - w087246 - p2 - w105579)).2
  have e2 := (((pl A n T).2.2.1 w779923).2.2.2.2.2.2.2.1 (a - b) (by
    rw [w654877, two_smul, hT]; linear_combination (norm := noncomm_ring) h1 - h2 - p1 - w087246 + p2 + w105579)).2.2
  constructor <;> refine smul_right_injective A (two_ne_zero (α := ℂ)) ?_ <;> simp only [two_smul]
  · linear_combination (norm := noncomm_ring) e1 + e2
  · linear_combination (norm := noncomm_ring) e1 - e2
end

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
section
variable {q : V →L⋆[ℂ] V →L[ℂ] ℂ} {σ : V →L[ℂ] V} (hs : ∀ u v, (q u (σ v)).re = (q v (σ u)).re) (hp : ∀ u, 0 ≤ (q u (σ u)).re)
include hs hp
theorem w133764 {P P' : V →L[ℂ] V} {s : ℝ} (ad : ∀ x y, q (P x) (σ y) = q x (σ (P' y))) (e : P * P' + P' * P = (s : ℂ) • 1) (x : V) :
    (q (P x) (σ (P x))).re ≤ s * (q x (σ x)).re := by
  have e0 : P (P' x) + P' (P x) = (s : ℂ) • x := congrArg (fun f : V →L[ℂ] V => f x) e
  have := hp (P' x)
  rw [← ad, hs] at this
  rw [ad, eq_sub_of_add_eq' e0, map_sub, map_sub, map_smul, map_smul, sub_re, smul_eq_mul, re_ofReal_mul]
  linarith
theorem w942729 {n : ℕ} {v : Fin n → V} {B : ℝ} (h : ∀ j, (q (v j) (σ (v j))).re ≤ B) : (q (∑ j, v j) (σ (∑ j, v j))).re ≤ n ^ 2 * B := by
  have k : ∀ i j, (q (v i) (σ (v j))).re ≤ B := fun i j => by
    have := hp (v i - v j)
    simp only [map_sub, _root_.sub_apply, sub_re] at this
    linarith [h i, h j, hs (v i) (v j)]
  simp only [map_sum, _root_.sum_apply, re_sum]
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => k _ _).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring
end

variable {n : ℕ}
theorem ex {ξ : E n →L[ℝ] ℂ} (h : ∀ w, ξ (I • w) = -I * ξ w) (w : E n) : ξ w = ∑ k, starRingEnd ℂ (w k) * ξ (Pi.single k 1) := by
  have s : ∀ (c : ℂ) (y : E n), ξ (c • y) = starRingEnd ℂ c * ξ y := fun c y => by
    have e : c • y = c.re • y + c.im • I • y := by
      conv_lhs => rw [← re_add_im c, add_smul, mul_smul]
      rfl
    rw [e, map_add, map_smul, map_smul, h]
    apply Complex.ext <;> simp
  have e : w = ∑ j, w j • (Pi.single j 1 : E n) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [e, map_sum]
  simp only [s]
theorem v321794 (w : E n) : w671236 1 w = ∑ k, normSq (w k) := by
  simp [w671236, dotProduct, mul_conj]
theorem w464246 (X : E n →L[ℝ] E n) (j : Fin n) (w : E n) : (w833574 j ∘L v034485 X) (I • w) = -I * (w833574 j ∘L v034485 X) w := by
  show ((1 / 2 : ℝ) • (X (I • w) + I • X (I • I • w))) j = -I * ((1 / 2 : ℝ) • (X w + I • X (I • w))) j
  rw [smul_smul I I w, I_mul_I, neg_one_smul, map_neg]
  simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, real_smul]
  push_cast
  linear_combination (2⁻¹ * X (I • w) j) * I_mul_I

theorem v122109 [FiniteDimensional ℂ V] (pl : w580170) (dl : w451153) (w072722 : w779446) (G : w451715 n V) (X : E n →L[ℝ] E n) (c : ℝ)
    (hX : ∀ w, w671236 1 (v034485 X w) ≤ c ^ 2 * w671236 1 w) (u : V) :
    (G.q (G.w076561 X u) (G.σ 1 (G.w076561 X u))).re ≤ (n * c) ^ 2 * (G.q u (G.σ 1 u)).re := by
  obtain ⟨c1, -, -, -, -, -, wt, -⟩ := dl n V G
  obtain ⟨w779923, w537118, w603763, -⟩ := w072722 n V G 1 PosDef.one
  have hs : ∀ u v, (G.q u (G.σ 1 v)).re = (G.q v (G.σ 1 u)).re := fun u v => by rw [← w537118 u v, ← G.w219955 v, conj_re]
  have hp : ∀ u, 0 ≤ (G.q u (G.σ 1 u)).re := fun u => by
    by_cases h : u = 0
    · simp [h]
    · exact (w603763 u h).le
  have A1 : ∀ j w, G.w136914 w * G.a j + G.a j * G.w136914 w = w j • 1 := fun j w => (add_comm _ _).trans ((c1 (w833574 j) w).1.trans (by
    congr 1
    show 1 / 2 * (w j - I * (I * w j)) = w j
    linear_combination (-(1 / 2) * w j) * I_mul_I))
  have A2 : ∀ j w, G.a j * G.w037855 w + G.w037855 w * G.a j = 0 := fun j w => (c1 (w833574 j) w).2.1.trans (by
    rw [show 1 / 2 * (w833574 j w + I * w833574 j (I • w)) = 0 from ?_, zero_smul]
    show 1 / 2 * (w j + I * (I * w j)) = 0
    linear_combination (1 / 2 * w j) * I_mul_I)
  have w800264 : ∀ ξ : E n →L[ℝ] ℂ, (∀ w, ξ (I • w) = -I * ξ w) → ∀ w, G.e ξ * G.w037855 w + G.w037855 w * G.e ξ = ξ w • 1 := fun ξ h w =>
    (c1 ξ w).2.1.trans (by
      congr 1
      rw [h]
      linear_combination (-(1 / 2) * ξ w) * I_mul_I)
  have w029086 : ∀ j w, G.b j * G.w037855 w + G.w037855 w * G.b j = starRingEnd ℂ (w j) • 1 := fun j w => w800264 (w391106 (w833574 j)) (fun w => by
    show starRingEnd ℂ (I * w j) = -I * starRingEnd ℂ (w j)
    rw [map_mul, conj_I]) w
  have i0 : ∀ Y w, G.i Y * G.w037855 w + G.w037855 w * G.i Y = 0 := fun Y w => (add_comm _ _).trans (w411697 (G.ii _ _) (G.ii _ _))
  have hT : G.T 1 = G.N - ∑ k, G.a k * G.b k - ∑ k, G.b' k * G.a' k := by
    simp only [w451715.T, w451715.L, w451715.Λ, inv_one, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, neg_smul, sub_neg_eq_add, smul_add, smul_smul, I_mul_I]
    abel
  have S : ∀ j, G.σ 1 * G.a j = G.b' j * G.σ 1 ∧ G.σ 1 * G.b' j = G.a j * G.σ 1 := fun j => w169351 pl hT w779923 (wt j).1 (wt j).2.2.2.1
    ((v015092 (fun k => G.w221971 _ _) fun k => G.w221971 _ _).trans (by simp))
    ((v015092 (fun k => (add_comm _ _).trans (A2 j _)) fun k => A1 j _).trans (by simp [Pi.single_apply, w451715.b']))
    ((v015092 (fun k => A2 k _) fun k => w029086 k _).trans (by simp [Pi.single_apply, apply_ite (starRingEnd ℂ)]))
    ((v015092 (fun k => w411697 (i0 _ _) (i0 _ _)) fun k => w079901 (i0 _ _) (i0 _ _)).trans (by simp))
  rw [w451715.w076561, _root_.sum_apply, mul_pow, mul_assoc]
  refine w942729 hs hp fun j => ?_
  have w747348 := w133764 hs hp (P := G.a' j) (P' := G.a j) (s := 1)
    (fun x y => ((c1 0 _).2.2.1 x _).trans (congrArg (G.q x) (congrArg (fun f : V →L[ℂ] V => f y) (S j).1).symm)) ((A1 j _).trans (by simp)) u
  have hξ := w464246 X j
  have hb : ∀ w, normSq ((w833574 j ∘L v034485 X) w) ≤ c ^ 2 * ∑ k, normSq (w k) := fun w => by
    have := hX w
    rw [v321794, v321794] at this
    exact (Finset.single_le_sum (f := fun k => normSq (v034485 X w k)) (fun k _ => normSq_nonneg _) (Finset.mem_univ j)).trans this
  generalize w833574 j ∘L v034485 X = ξ at hξ hb
  have e1 : w391106 ξ = ∑ k, starRingEnd ℂ (ξ (Pi.single k 1)) • w833574 k := ContinuousLinearMap.ext fun w => by
    show starRingEnd ℂ (ξ w) = _
    rw [ex hξ w]
    simp [w833574, mul_comm]
  have w583709 := w133764 hs hp (P := G.e ξ) (P' := ∑ k, starRingEnd ℂ (ξ (Pi.single k 1)) • G.b' k) (s := ∑ k, normSq (ξ (Pi.single k 1)))
    (fun x y => (G.w745872 _ _ _).trans (congrArg (G.q x) (by
      simp only [e1, map_sum, map_smul, _root_.sum_apply, _root_.smul_apply]
      exact Finset.sum_congr rfl fun k _ => congrArg _ (congrArg (fun f : V →L[ℂ] V => f y) (S k).2).symm))) (by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ofReal_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_smul_comm, smul_mul_assoc, ← smul_add, w451715.b', w800264 ξ hξ, smul_smul, normSq_eq_conj_mul_self]) (G.a' j u)
  have h3 := hb fun k => ξ (Pi.single k 1)
  rw [ex hξ] at h3
  simp only [← normSq_eq_conj_mul_self, ← ofReal_sum, normSq_ofReal] at h3
  have s0 : 0 ≤ ∑ k, normSq (ξ (Pi.single k 1)) := Finset.sum_nonneg fun k _ => normSq_nonneg _
  generalize ∑ k, normSq (ξ (Pi.single k 1)) = s at w583709 h3 s0
  have s1 : s ≤ c ^ 2 := by
    rcases s0.eq_or_lt with h | h
    · exact h ▸ sq_nonneg c
    · exact le_of_mul_le_mul_right h3 h
  exact w583709.trans (mul_le_mul s1 (w747348.trans_eq (one_mul _)) (hp _) (sq_nonneg c))
end w167404

theorem w591491 : w580170 → w175199 → w306521 → w451153 → w544336 → w779446 → w938880 := by
  intro pl w446746 w733344 dl fl w072722 n V _ _ _ G g X c p hX u
  obtain ⟨-, -, A, A', a, a', r, l, d, rfl⟩ := (w446746 n).2.1 g p
  obtain ⟨g1, g2, -, -, w120277, -⟩ := w733344 n V G
  obtain ⟨-, -, -, n1, -, w570428⟩ := (w446746 n).1 A a
  have k := (((dl n V G).2.2.2.1 A (A ∘L X ∘L A') X (by
    rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, l, ContinuousLinearMap.comp_id])).2 a).1
  have s := ((fl n V G 1 PosDef.one).2.2.2.2.2.2.2 A a d.ne').2.2.2.2
  have H : ∀ v, (G.q (G.Γ A v) (G.σ (pull A 1) (G.Γ A v))).re = A.det * (G.q v (G.σ 1 v)).re := fun v => by
    rw [← show G.Γ A (G.σ 1 v) = G.σ (pull A 1) (G.Γ A v) from congrArg (fun f : V →L[ℂ] V => f v) s, w120277, re_ofReal_mul]
  obtain ⟨v, rfl⟩ : ∃ v, G.Γ A v = u := ⟨G.Γ A' u, congrArg (fun f : V →L[ℂ] V => f u) (show G.Γ A * G.Γ A' = 1 by rw [← g2, l, g1])⟩
  rw [← show G.Γ A (G.w076561 (A ∘L X ∘L A') v) = G.w076561 X (G.Γ A v) from congrArg (fun f : V →L[ℂ] V => f v) k, H, H, mul_left_comm]
  refine mul_le_mul_of_nonneg_left (w167404.v122109 pl dl w072722 G _ c (fun w => ?_) v) d.le
  have := hX (A' w)
  rw [(w570428 1).2.1, (w570428 1).2.1, show A (A' w) = w from congrArg (fun f : E n →L[ℝ] E n => f w) r] at this
  rw [(n1 _).1, (((w446746 n).1 A' a').2.2.2.1 X).2]
  exact this

end w675311.w776185
