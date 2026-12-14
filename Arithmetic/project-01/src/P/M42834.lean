import P.M47487

noncomputable section
open Complex Polynomial
namespace w675311.w776185
namespace w914779
section
variable {A : Type} [Ring A] [Algebra ℂ A] {x y z : A}
def w964983 (x y : A) : Prop := x * y + y * x = 0
omit [Algebra ℂ A] in
theorem w964983.symm (h : w964983 x y) : w964983 y x := (add_comm _ _).trans h
theorem w964983.w075181 (h : w964983 x z) (k : w964983 y z) (c d : ℂ) : w964983 (c • (x + d • y)) z ∧ w964983 (c • (x - d • y)) z := by
  unfold w964983 at *
  constructor <;> simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, sub_mul, mul_sub, eq_neg_of_add_eq_zero_left h, eq_neg_of_add_eq_zero_left k] <;> module
omit [Algebra ℂ A] in
theorem w964983.w067924 (h : w964983 x z) (k : w964983 y z) : Commute (x * y) z := by
  rw [Commute, SemiconjBy, mul_assoc, eq_neg_of_add_eq_zero_left k, mul_neg, ← mul_assoc, eq_neg_of_add_eq_zero_left h, neg_mul, neg_neg, mul_assoc]
theorem w964983.v728589 (h : w964983 x x) : x * x = 0 := (smul_eq_zero_iff_right (two_ne_zero (α := ℂ))).1 ((two_smul ℂ _).trans h)
end
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {n : ℕ} {u : V} {v : ℕ → ℂ}
theorem w964983.v644959 {x y : V →L[ℂ] V} (h : w964983 x y) (u : V) : x (y u) = -y (x u) := eq_neg_of_add_eq_zero_left (DFunLike.congr_fun h u)
theorem v751435 {T : V →L[ℂ] V} {μ : ℂ} (h : T u = μ • u) (p : ℂ[X]) : aeval T p u = p.eval μ • u := by
  induction p using Polynomial.induction_on with
  | C a => simp [Algebra.algebraMap_eq_smul_one]
  | add p q a b => simp [a, b, add_smul]
  | monomial k a e => rw [pow_succ, ← mul_assoc, map_mul, aeval_X, mul_apply_eq_comp, h, map_smul, e, eval_mul (q := X), eval_X, smul_smul, mul_comm]
theorem v062926 (w573381 : ∀ j, v j = n - 2 * j) {T : V →L[ℂ] V} {k : ℕ} (l : k ≤ n) (h : T u = v k • u) : aeval T (Lagrange.basis (Finset.range (n + 1)) v k) u = u := by
  rw [v751435 h, Lagrange.eval_basis_self (fun a _ b _ e => by simpa [w573381] using e) (Finset.mem_range_succ_iff.2 l), one_smul]
theorem v989340 {P : Fin n → V →L[ℂ] V} (i : ∀ j, P j * P j = P j) (c : ∀ j k, Commute (P j) (P k)) {F : V →L[ℂ] V} (h : ∀ u, (∀ j, P j u = u ∨ P j u = 0) → F u = 0) : F = 0 := by
  have a : ∀ (s : Finset (Fin n)) u, (∀ j ∉ s, P j u = u ∨ P j u = 0) → F u = 0 := fun s => by
    induction s using Finset.induction_on with
    | empty => exact fun u q => h u fun j => q j (by simp)
    | insert a s _ ih =>
      intro u q
      have e : ∀ j, P j (P a u) = P a (P j u) := fun j => DFunLike.congr_fun (c j a) u
      have f : P a (P a u) = P a u := DFunLike.congr_fun (i a) u
      rw [← add_sub_cancel (P a u) u, map_add, ih, ih, add_zero] <;> intro j m <;> rcases eq_or_ne j a with rfl | t
      · simp [f]
      · rcases q j (by simp [m, t]) with w | w <;> simp [e, w]
      · simp [f]
      · rcases q j (by simp [m, t]) with w | w <;> simp [e, w]
  exact ContinuousLinearMap.ext fun u => a Finset.univ u (by simp)
theorem w133764 (w573381 : ∀ j, v j = n - 2 * j) {c d : Fin n → V →L[ℂ] V} (cc : ∀ j k, w964983 (c j) (c k)) (w396367 : ∀ j k, w964983 (d j) (d k)) (cd : ∀ j k, j ≠ k → w964983 (c j) (d k)) (one : ∀ j, c j * d j + d j * c j = 1)
    {T : V →L[ℂ] V} (hT : ∀ u, T u = (n : ℂ) • u - (2 : ℂ) • ∑ j, c j (d j u)) :
    aeval T (Lagrange.nodal (Finset.range (n + 1)) v) = 0 ∧ ∀ u, aeval T (Lagrange.basis (Finset.range (n + 1)) v 0) u = u ↔ ∀ j, d j u = 0 := by
  classical
  have e : ∀ j, d j * (c j * d j) = d j := fun j => by rw [← mul_assoc, eq_sub_of_add_eq' (one j), sub_mul, one_mul, mul_assoc, (w396367 j j).v728589, mul_zero, sub_zero]
  have k := fun F => v989340 (F := F) (P := fun j => c j * d j) (fun j => by rw [mul_assoc, e]) fun j k => (eq_or_ne j k).elim (fun e => e ▸ .refl _) fun t =>
    ((cc j k).w067924 (cd k j t.symm).symm).mul_right ((cd j k t).w067924 (w396367 j k))
  have g : ∀ u, (∀ j, c j (d j u) = u ∨ c j (d j u) = 0) → ∃ m ≤ n, T u = v m • u ∧ (m = 0 → ∀ j, d j u = 0) := fun u q =>
    ⟨(Finset.univ.filter fun j => c j (d j u) ≠ 0).card, (Finset.card_filter_le _ _).trans (by simp), by
      rw [hT, ← Finset.sum_filter_ne_zero, Finset.sum_congr rfl fun j m => (q j).resolve_right (Finset.mem_filter.1 m).2, Finset.sum_const, w573381, sub_smul, mul_smul,
        Nat.cast_smul_eq_nsmul ℂ (Finset.card _)], fun z j => (DFunLike.congr_fun (e j) u).symm.trans (by
      rw [mul_apply_eq_comp, mul_apply_eq_comp, not_not.1 (Finset.filter_eq_empty_iff.1 (Finset.card_eq_zero.1 z) (Finset.mem_univ j)), map_zero])⟩
  refine ⟨k _ fun u q => ?_, fun u => ⟨fun h j => ?_, fun h => v062926 w573381 n.zero_le (by simp [hT, h, w573381])⟩⟩
  · obtain ⟨m, l, a, -⟩ := g u q
    rw [v751435 a, Lagrange.eval_nodal_at_node (Finset.mem_range_succ_iff.2 l), zero_smul]
  rw [← h]
  refine DFunLike.congr_fun (k (d j * aeval T (Lagrange.basis (Finset.range (n + 1)) v 0)) fun u q => ?_) u
  obtain ⟨m, l, a, b⟩ := g u q
  rw [mul_apply_eq_comp, v751435 a, map_smul]
  rcases eq_or_ne 0 m with z | z
  · rw [b z.symm, smul_zero]
  · rw [Lagrange.eval_basis_of_ne z (Finset.mem_range_succ_iff.2 l), zero_smul]
theorem wt {T Y : V →L[ℂ] V} {c : ℂ} (h : T * Y - Y * T = c • Y) (u : V) : T (Y u) = Y (T u) + c • Y u := eq_add_of_sub_eq' (DFunLike.congr_fun h u)
theorem v072991 {Y : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)} (h : ∀ k, Y (Pi.single k 1) = 0 ∧ Y (I • Pi.single k 1) = 0) : Y = 0 := ContinuousLinearMap.ext fun w => by
  have e : w = ∑ k, ((w k).re • (Pi.single k 1 : (Fin n → ℂ)) + (w k).im • I • (Pi.single k 1 : (Fin n → ℂ))) := funext fun j => by simp [Pi.single_apply, Finset.sum_add_distrib]
  rw [e]
  simp only [map_sum, map_add, map_smul, h, smul_zero, add_zero, Finset.sum_const_zero, zero_apply]
end w914779
theorem w914779.w233357 {n : ℕ} (Y : E n →L[ℝ] E n) (w : E n) : v034485 Y (I • w) = -I • v034485 Y w := by
  ext j
  simp [v034485, w473444, smul_smul]
  linear_combination (2⁻¹ * Y (I • w) j) * I_mul_I
open w914779

theorem w354557 : w580170 → w451153 → w799279 := by
  intro pl dl n V _ _ _ G
  obtain ⟨d1, d2, -, -, -, w644158, w933416, -, w458786, w701588, w932646, w714907, w098115⟩ := dl n V G
  have ii : ∀ w w', w964983 (G.w136914 w) (G.w136914 w') ∧ w964983 (G.w037855 w) (G.w136914 w') ∧ w964983 (G.w037855 w) (G.w037855 w') := fun w w' =>
    have p := fun X => w964983.w075181 (G.ii w' X) (G.ii (I • w') X) (1 / 2) I
    ⟨(w964983.w075181 (p w).2.symm (p _).2.symm _ _).2, (w964983.w075181 (p w).2.symm (p _).2.symm _ _).1, (w964983.w075181 (p w).1.symm (p _).1.symm _ _).1⟩
  have w141433 : ∀ j w, G.a j * G.w136914 w + G.w136914 w * G.a j = w j • 1 := fun j w => (d1 _ w).1.trans (congrArg (· • 1) (by
    show 1 / 2 * (w j - I * (I * w j)) = w j
    linear_combination (-1 / 2 * w j) * I_mul_I))
  have w128421 : ∀ j k, G.b j * G.b' k + G.b' k * G.b j = (Pi.single k 1 : E n) j • 1 := fun j k => (d1 _ _).2.1.trans (congrArg (· • 1) (by
    by_cases e : j = k <;> simp [w391106, w833574, e]
    norm_num))
  have w085426 : ∀ j k, w964983 (G.a j) (G.b' k) := fun j k => (d1 _ _).2.1.trans (by
    by_cases e : j = k <;> simp [w833574, e])
  have a1 : ∀ j, G.a' j * G.a j + G.a j * G.a' j = 1 := fun j => (add_comm _ _).trans ((w141433 j _).trans (by simp))
  have t2 : ∀ u, (G.N + G.h) u = (n : ℂ) • u - (2 : ℂ) • ∑ j, G.a' j (G.a j u) := fun u => by
    simp [w451715.N, w451715.h, eq_sub_of_add_eq' (a1 _), Finset.sum_add_distrib, Nat.cast_smul_eq_nsmul, two_smul]
    abel
  obtain ⟨g1, w731638⟩ := w133764 (v := v272779 n) (fun _ => rfl) (c := G.b) (d := G.b') (T := G.N - G.h) (fun _ _ => G.w221971 _ _) (fun _ _ => (ii _ _).2.2) (fun j k t => (w128421 j k).trans (by simp [t]))
    (fun j => (w128421 j j).trans (by simp)) fun u => by
      simp [w451715.N, w451715.h, Finset.sum_add_distrib, Nat.cast_smul_eq_nsmul, two_smul]
      abel
  obtain ⟨g2, w969539⟩ := w133764 (v := v272779 n) (fun _ => rfl) (c := G.a') (d := G.a) (fun _ _ => (ii _ _).1) (fun _ _ => G.w221971 _ _) (fun j k t => w964983.symm ((w141433 k _).trans (by simp [t.symm]))) a1 t2
  have w020806 : G.q G.top G.top = 1 := G.w243277
  have w393090 : ∀ w j, G.a j (G.w136914 w G.top) = w j • G.top := fun w j => by simpa [(w932646 j).1] using DFunLike.congr_fun (w141433 j w) G.top
  refine ⟨g1, g2, w731638, w969539, fun u h p => ?_, fun w j => ⟨w393090 w j, ((ii _ w).2.1.v644959 _).trans (by rw [show G.w037855 _ G.top = 0 from (w932646 j).2, map_zero, neg_zero])⟩, fun Y => ?_, fun g w => ?_⟩
  · obtain ⟨-, -, -, w182631, -, -, -, w849435, -⟩ := (pl _ n _).2.2.1 g2
    have s : (G.N + G.h) (v780494 n 1 (G.N + G.h) u) = v272779 n 1 • v780494 n 1 (G.N + G.h) u := DFunLike.congr_fun (w182631 1) u
    rw [p, t2, v272779, sub_smul, Nat.cast_one, mul_one, sub_right_inj, smul_right_inj two_ne_zero] at s
    rw [(d1 0 _).2.2.2, sum_apply]
    refine s.symm.trans (Finset.sum_congr rfl fun j _ => ?_)
    have w : w654877 (G.N + G.h) (G.a j) 2 := by
      rw [w654877, add_mul, mul_add, add_sub_add_comm, (w933416 j).1, (w933416 j).2.2.2.2.1, ← add_smul, one_add_one_eq_two]
    have f : G.a j (v780494 n 1 (G.N + G.h) u) = v780494 n 0 (G.N + G.h) (G.a j u) := DFunLike.congr_fun ((w849435 _ w).2.1 0) u
    rw [p] at f
    obtain ⟨c, e⟩ := w714907 (G.a j u) fun k => ⟨(w969539 _).1 f.symm k, by rw [(w085426 j k).symm.v644959, h, map_zero, neg_zero]⟩
    simp [e, w020806]
  · have k : G.w076561 Y G.top = ∑ j, G.e (w833574 j ∘L v034485 Y) (G.a' j G.top) := sum_apply _ _ _
    have w574703 : ∀ ξ, w654877 G.h (G.e ξ) 1 := fun ξ => by
      rw [w654877, w644158, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, sub_sub_sub_cancel_right, d2, one_smul, ContinuousLinearMap.comp_id]
    have h0 : G.h (G.w076561 Y G.top) = 0 := by
      rw [k, map_sum]
      exact Finset.sum_eq_zero fun j _ => by simp [wt (w574703 _), wt (w933416 j).2.2.2.2.2.2.1, w701588]
    have n1 : G.N (G.w076561 Y G.top) = v272779 n 1 • G.w076561 Y G.top := by rw [wt (w098115 Y).1, w458786, map_smul, ← add_smul, v272779, Nat.cast_one, mul_one, sub_eq_add_neg]
    refine and_assoc.1 ⟨?_, fun z => v072991 fun l => ?_⟩
    · rcases Nat.eq_zero_or_pos n with rfl | n0
      · simp [k]
      · exact ⟨v062926 (v := v272779 n) (fun _ => rfl) n0 (by simp [h0, n1]), v062926 (v := v272779 n) (fun _ => rfl) n0 (by simp [h0, n1])⟩
    suffices e : v034485 Y (Pi.single l 1) = 0 from ⟨e, by rw [w233357, e, smul_zero]⟩
    ext j
    have e : G.e (w833574 j ∘L v034485 Y) G.top = 0 := by
      have := congrArg (G.a j) (k.symm.trans z)
      simpa [w964983.v644959 (x := G.a j) (G.w221971 _ _), w451715.a', w393090, Pi.single_apply, apply_ite (G.e _)] using this
    have f := congrArg (G.q G.top) (DFunLike.congr_fun (d1 (w833574 j ∘L v034485 Y) (Pi.single l 1)).2.1 G.top)
    rw [add_apply, mul_apply_eq_comp, mul_apply_eq_comp, e, show G.w037855 _ G.top = 0 from (w932646 l).2] at f
    simp only [map_zero, add_zero, smul_apply, one_apply_eq_self, map_smul, w020806, smul_eq_mul, mul_one, ContinuousLinearMap.comp_apply, w233357] at f
    replace f : 0 = 1 / 2 * (v034485 Y (Pi.single l 1) j + I * (-I * v034485 Y (Pi.single l 1) j)) := f
    show v034485 Y (Pi.single l 1) j = 0
    linear_combination -f + (1 / 2 * v034485 Y (Pi.single l 1) j) * I_mul_I
  have e : ∀ j k, G.a j (G.b k (G.w136914 w G.top)) = -(w j • G.b k G.top) := fun j k => by rw [w964983.v644959 (x := G.a j) (y := G.b k) (G.w221971 _ _), w393090, map_smul]
  simp only [w451715.L, smul_apply, sum_apply, mul_apply_eq_comp, e, smul_neg, Finset.sum_neg_distrib, neg_smul,
    Finset.sum_smul, smul_smul, mul_comm (w _)]
  rw [Finset.sum_comm]
end w675311.w776185
