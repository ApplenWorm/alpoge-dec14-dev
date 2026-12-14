import P.M61093
import P.M70304
import P.M79497
import P.M03556
import P.M38769
import P.M06486

noncomputable section
namespace w403962.w180618.w683542
open w439130
open D Polynomial

variable {F : Type} [Field F]

section w075803
variable [NumberField F]

private theorem w051990 (x : F) : 0 ≤ w351061.ht x := by
  unfold w351061.ht
  exact div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem w505886 : w351061.ht (1 : F) = 0 := by
  unfold w351061.ht; rw [Height.logHeight₁_one, zero_div]

private theorem w472959 : w351061.ht (0 : F) = 0 := by
  unfold w351061.ht; rw [Height.logHeight₁_zero, zero_div]

private theorem w112910 (x y : F) : w351061.ht (x + y) ≤
    Real.log 2 + w351061.ht x + w351061.ht y := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_add_le x y
  rw [show ((Height.totalWeight F : ℕ) : ℝ) = Module.finrank ℚ F by
    exact_mod_cast NumberField.totalWeight_eq_finrank F] at h
  unfold w351061.ht
  rw [show Real.log 2 = Module.finrank ℚ F * Real.log 2 / Module.finrank ℚ F from
    (mul_div_cancel_left₀ (Real.log 2) hd.ne').symm, ← add_div, ← add_div]
  gcongr

private theorem w586136 (x y : F) : w351061.ht (x * y) ≤ w351061.ht x + w351061.ht y := by
  unfold w351061.ht
  rw [← add_div]
  gcongr
  exact Height.logHeight₁_mul_le x y

private theorem w713931 (x : F) : w351061.ht x⁻¹ = w351061.ht x := by
  unfold w351061.ht; rw [Height.logHeight₁_inv]

private theorem w802837 (x y : F) : w351061.ht (x / y) ≤ w351061.ht x + w351061.ht y := by
  rw [div_eq_mul_inv]
  have h := w586136 x y⁻¹
  rwa [w713931] at h

private theorem w677842 : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

private theorem w455583 {n N : ℕ} (hn : n ≤ N) : w351061.ht (n : F) ≤ N := by
  have h : w351061.ht (n : F) ≤ n * Real.log 2 := by
    induction n with
    | zero => simp only [Nat.cast_zero, zero_mul, w472959, le_refl]
    | succ n ih =>
      push_cast
      have h := w112910 (n : F) 1
      rw [w505886] at h
      have := ih (by omega)
      linarith
  have hnN : (n : ℝ) ≤ N := by exact_mod_cast hn
  have h2 := w677842
  have h0 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  nlinarith

private theorem w615235 (H : (w387038 F)[X]) : 0 ≤ v152075 H := by
  unfold v152075 v088786
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => w051990 _

private theorem w253682 {P c : Fin 3 → F} {a : F} (hP : ∀ k, P k = a * c k) (ha : a ≠ 0)
    {i j : Fin 3} (hi : P i ≠ 0) {B : Fin 3 → ℝ} (hB : ∀ k, w351061.ht (c k) ≤ B k) {M : ℝ}
    (hM : 0 ≤ M)
    (w286148 : ∀ k l, k ≠ l → B k + B l ≤ M) : w351061.ht (P j / P i) ≤ M := by
  have hci : c i ≠ 0 := by
    intro h; apply hi; rw [hP i, h, mul_zero]
  rw [hP j, hP i, mul_div_mul_left _ _ ha]
  by_cases hij : j = i
  · subst hij; rw [div_self hci, w505886]; exact hM
  · exact (w802837 _ _).trans ((add_le_add (hB j) (hB i)).trans (w286148 j i hij))

end w075803

private theorem w119904 {N : ℕ} {G : MvPolynomial (Fin 3) F}
    (hH : G.IsHomogeneous N)
    (a : F) (c : Fin 3 → F) : MvPolynomial.eval (fun k => a * c k) G =
        a ^ N * MvPolynomial.eval c G := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have w795580 := hH.degree_eq_sum_deg_support hm
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← w795580]
  ring

private theorem w912667 (H : (w387038 F)[X]) : lift F H = H := by
  have e : (MvPolynomial.map (algebraMap F F) : w387038 F →+* w387038 F) = RingHom.id _ :=
    RingHom.ext fun p => by rw [Algebra.algebraMap_self, MvPolynomial.map_id]; rfl
  simp only [lift, e, Polynomial.map_id]
theorem w035785 [NumberField F] {N : ℕ} {G : MvPolynomial (Fin 3) F} (hH : G.IsHomogeneous N)
    {u v : ℕ}
    (hu : u ≤ N) (w573381 : v ≤ N) (hc : MvPolynomial.eval ![(u : F), 1, (v : F)] G ≠ 0) {P : Fin 3 → F}
    (hPG : MvPolynomial.eval P G = 0) {i j : Fin 3} (hi : P i ≠ 0) :
    w351061.ht (P j / P i) ≤ 2 * v152075 (w043798 G u v) + 3 * (N + 1) ^ 2 ∨
      ∃ s t : F, v080867 (w043798 G u v) 1 s t = 0 ∧
        w351061.ht (P j / P i) ≤ 2 * v152075 (w043798 G u v) + 3 * (N + 1) ^ 3 * (1 + w351061.ht t) := by
  have hF : w042895 1 N (w043798 G (u : F) (v : F)) := w616339 hH hc
  have w875819 : 0 ≤ v152075 (w043798 G (u : F) (v : F)) := w615235 _
  have hu' : w351061.ht (u : F) ≤ N := w455583 hu
  have hv' : w351061.ht (v : F) ≤ N := w455583 w573381
  have w463900 := w677842
  have w595136 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have w107972 : ∀ a b d : F, v080867 (w043798 G (u : F) (v : F)) a b d =
      (MvPolynomial.eval ![(u : F), 1, (v : F)] G)⁻¹ * MvPolynomial.eval
          ![a + u * b, b, d + v * b] G := by
    intro a b d
    have h := w059661 F G (u : F) (v : F) a b d
    simp only [w912667, Algebra.algebraMap_self, RingHom.id_apply] at h
    exact h
  obtain ⟨x, hx0⟩ : ∃ x : F, P 0 = x + u * P 1 := ⟨P 0 - u * P 1, by ring⟩
  obtain ⟨z, hz2⟩ : ∃ z : F, P 2 = z + v * P 1 := ⟨P 2 - v * P 1, by ring⟩
  have w957631 : ![x + u * P 1, P 1, z + v * P 1] = P := by
    ext k; fin_cases k <;> simp [hx0, hz2]
  by_cases hx : x = 0
  ·
    subst hx
    left
    have hM : (0 : ℝ) ≤ 2 * v152075 (w043798 G (u : F) (v : F)) + 3 * (N + 1) ^ 2 := by positivity
    by_cases hy : P 1 = 0
    · have hP0 : P 0 = 0 := by rw [hx0, hy, mul_zero, add_zero]
      have ha : P 2 ≠ 0 := by
        intro h2; apply hi; fin_cases i <;> simp [hP0, hy, h2]
      refine w253682 (c         := ![0, 0, 1]) (a := P 2) (B := fun _ => 0) ?_ ha hi ?_ hM ?_
      · intro k; fin_cases k <;> simp [hP0, hy]
      · intro k; fin_cases k <;> simp [w472959, w505886]
      · intro k l _
        show (0 : ℝ) + 0 ≤ _
        linarith
    · have w135205 : v080867 (w043798 G (u : F) (v : F)) 0 (P 1) z = 0 := by
        rw [w107972, w957631, hPG, mul_zero]
      have hzy : w351061.ht (z / P 1) ≤ v152075 (w043798 G (u : F) (v : F)) + (N + 1) ^ 2 := by
        by_cases hz : z = 0
        · rw [hz, zero_div, w472959]; positivity
        · rw [← inv_div, w713931]
          exact w870703 hF hz w135205
      have h2 : w351061.ht (z / P 1 + v) ≤ 1 + (v152075 (w043798 G (u : F) (v : F)) + (N + 1) ^ 2) + N := by
        have := w112910 (z / P 1) (v : F)
        linarith
      refine w253682 (c := ![(u : F), 1, z / P 1 + v]) (a := P 1)
        (B := ![(N : ℝ), 0, 1 + (v152075 (w043798 G (u : F) (v : F)) + (N + 1) ^ 2) + N]) ?_ hy hi ?_ hM ?_
      · intro k; fin_cases k
        · simp [hx0, mul_comm]
        · simp
        · simp only [Fin.reduceFinMk, Matrix.cons_val, hz2]
          field_simp
      · intro k; fin_cases k
        · simpa using hu'
        · simp [w505886]
        · simpa using h2
      · have hsq : 2 * (N : ℝ) + 1 ≤ (N + 1) ^ 2 := by nlinarith
        intro k l w794563
        fin_cases k <;> fin_cases l <;> simp at w794563 ⊢ <;> nlinarith
  ·
    right
    have hN : N ≠ 0 := by
      rintro rfl
      have h0 : G.totalDegree = 0 := Nat.le_zero.mp hH.totalDegree_le
      have hC : G = MvPolynomial.C (G.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
      apply hc
      rw [hC, MvPolynomial.eval_C]
      rw [hC, MvPolynomial.eval_C] at hPG
      exact hPG
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
    set s := P 1 / x with hs
    set t := z / x with ht
    have hPc : ∀ k, P k = x * ![1 + u * s, s, t + v * s] k := by
      intro k; fin_cases k
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, hx0, hs]
        field_simp
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, hs]
        field_simp
      · simp only [Fin.reduceFinMk, Matrix.cons_val, hz2, hs, ht]
        field_simp
    have hst : v080867 (w043798 G (u : F) (v : F)) 1 s t = 0 := by
      rw [w107972]
      have h := w119904 hH x ![1 + u * s, s, t + v * s]
      rw [show (fun k => x * ![1 + u * s, s, t + v * s] k) = P from (funext hPc).symm, hPG] at h
      have h' : MvPolynomial.eval ![1 + u * s, s, t + v * s] G = 0 := by
        rcases mul_eq_zero.mp h.symm with h1 | h1
        · exact absurd (pow_eq_zero_iff hN |>.mp h1) hx
        · exact h1
      rw [h', mul_zero]
    refine ⟨s, t, hst, ?_⟩
    have w718680 := w560716 hF hst
    have w147913 := w051990 t
    have hsn := w051990 s
    have h0 : w351061.ht (1 + u * s) ≤ 1 + N + w351061.ht s := by
      have h1 := w112910 (1 : F) (u * s)
      have h2 := w586136 (u : F) s
      rw [w505886] at h1
      linarith
    have h2 : w351061.ht (t + v * s) ≤ 1 + N + w351061.ht t + w351061.ht s := by
      have h1 := w112910 t (v * s)
      have h2 := w586136 (v : F) s
      linarith
    have w078760 : (1 : ℝ) ≤ (N + 1) ^ 3 := by nlinarith
    have w570746 : 2 * ((N : ℝ) + 1) + 2 * (N + 1) ^ 2 ≤ 3 * (N + 1) ^ 3 := by nlinarith
    have hmt : w351061.ht t ≤ (N + 1) ^ 3 * w351061.ht t := by nlinarith
    have hM : (0 : ℝ) ≤ 2 * v152075 (w043798 G (u : F) (v : F)) + 3 * (N + 1) ^ 3 * (1 + w351061.ht t) := by
      have : (0 : ℝ) ≤ 3 * (N + 1) ^ 3 * (1 + w351061.ht t) :=
          mul_nonneg (by positivity) (by linarith)
      linarith
    refine w253682 hPc hx hi
      (B := ![1 + N + w351061.ht s, w351061.ht s, 1 + N + w351061.ht t + w351061.ht s]) ?_ hM ?_
    · intro k; fin_cases k
      · simpa using h0
      · exact le_rfl
      · simpa using h2
    · intro k l w794563
      fin_cases k <;> fin_cases l <;> simp at w794563 ⊢ <;> nlinarith

end w403962.w180618.w683542
