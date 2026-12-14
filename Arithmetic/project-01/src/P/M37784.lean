import P.M56965
import P.M76866

namespace w595962

open Height Module

variable {B B' : ℝ} {z w : ℂ}

open w351061 w439130.w060234 in
private theorem w165037 {K : Type} [Field K] [NumberField K] {x : K} :
    logHeight₁ x ≤ B * finrank ℚ K ↔ ht x ≤ B :=
  (div_le_iff₀ (by exact_mod_cast finrank_pos)).symm

private theorem w753737 {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] (i : K →+* ℂ)
    (j : L →+* ℂ) : ∃ (M : Type) (_ : Field M) (_ : NumberField M) (k : M →+* ℂ) (φ : K →+* M) (ψ : L →+* M),
      (∀ x, k (φ x) = i x) ∧ ∀ y, k (ψ y) = j y := by
  have := i.toRatAlgHom.equivFieldRange.toLinearEquiv.finiteDimensional
  have := j.toRatAlgHom.equivFieldRange.toLinearEquiv.finiteDimensional
  let M : IntermediateField ℚ ℂ := i.toRatAlgHom.fieldRange ⊔ j.toRatAlgHom.fieldRange
  have : FiniteDimensional ℚ M := IntermediateField.finiteDimensional_sup _ _
  exact ⟨M, inferInstance, {}, algebraMap M ℂ,
    i.codRestrict M fun x => (le_sup_left : _ ≤ M) ⟨x, rfl⟩, j.codRestrict M fun y => (le_sup_right : _ ≤ M) ⟨y, rfl⟩,
    fun _ => rfl, fun _ => rfl⟩

private theorem w623600.w149267 (h : w623600 B z) (h' : w623600 B' w) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (k : M →+* ℂ) (x y : M), k x = z ∧ k y = w ∧
      logHeight₁ x ≤ B * finrank ℚ M ∧ logHeight₁ y ≤ B' * finrank ℚ M := by
  obtain ⟨K, _, _, i, x, rfl, hx⟩ := h
  obtain ⟨L, _, _, j, y, rfl, hy⟩ := h'
  obtain ⟨M, _, _, k, φ, ψ, hφ, hψ⟩ := w753737 i j
  rw [w165037] at hx hy
  exact ⟨M, _, ‹_›, k, φ x, ψ y, hφ x, hψ y, w165037.2 ((w439130.w060234.w388556 φ x).trans_le hx),
    w165037.2 ((w439130.w060234.w388556 ψ y).trans_le hy)⟩

theorem w623600.mono (h : w623600 B z) (hB : B ≤ B') : w623600 B' z := by
  obtain ⟨K, _, _, i, x, e, hx⟩ := h
  exact ⟨K, _, ‹_›, i, x, e, hx.trans (mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg _))⟩

theorem w623600.map (h : w623600 B z) (σ : RingAut ℂ) : w623600 B (σ z) := by
  obtain ⟨K, _, _, i, x, rfl, hx⟩ := h
  exact ⟨K, _, ‹_›, (σ : ℂ →+* ℂ).comp i, x, rfl, hx⟩

theorem w623600.v021012 (h : w623600 B z) : IsAlgebraic ℚ z := by
  obtain ⟨K, _, _, i, x, rfl, -⟩ := h
  exact (Algebra.IsAlgebraic.isAlgebraic x).algHom i.toRatAlgHom

theorem w623600.w443546 {K : Type} [Field K] [NumberField K] {i : K →+* ℂ} {x : K} (h : w623600 B (i x)) :
    logHeight₁ x ≤ B * finrank ℚ K := by
  obtain ⟨L, _, _, j, y, e, hy⟩ := h
  obtain ⟨M, _, _, k, φ, ψ, hφ, hψ⟩ := w753737 i j
  have hxy : φ x = ψ y := k.injective (by rw [hφ, hψ, e])
  rw [w165037] at hy ⊢
  rwa [← w439130.w060234.w388556 φ, hxy, w439130.w060234.w388556]

theorem w623600.mul (h : w623600 B z) (h' : w623600 B' w) : w623600 (B + B') (z * w) := by
  obtain ⟨M, _, _, k, x, y, rfl, rfl, hx, hy⟩ := h.w149267 h'
  exact ⟨M, _, ‹_›, k, x * y, map_mul k x y, by linarith [logHeight₁_mul_le x y]⟩

theorem w623600.add (h : w623600 B z) (h' : w623600 B' w) : w623600 (B + B' + 1) (z + w) := by
  obtain ⟨M, _, _, k, x, y, rfl, rfl, hx, hy⟩ := h.w149267 h'
  refine ⟨M, _, ‹_›, k, x + y, map_add k x y, ?_⟩
  have e := logHeight₁_add_le x y
  rw [NumberField.totalWeight_eq_finrank] at e
  have l : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  linarith [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (finrank ℚ M) : (0 : ℝ) ≤ _)]

theorem w412408 (t : ℕ) : w623600 t t := by
  exact ⟨ℚ, _, inferInstance, algebraMap ℚ ℂ, t, map_natCast _ t, w165037.2 (w439130.w060234.w644862 t)⟩

theorem w623600.v227210 {d : ℕ} {z : Fin d → ℂ} (h : ∀ j, w623600 B (z j)) : w623600 (d * B) (∏ j, z j) := by
  induction d with
  | zero => exact ⟨ℚ, _, inferInstance, algebraMap ℚ ℂ, 1, by simp, by simp⟩
  | succ d k =>
    rw [Fin.prod_univ_succ]
    exact ((h 0).mul (k fun j => h j.succ)).mono (le_of_eq (by push_cast; ring))

private theorem w623600.v078602 {d : ℕ} {z : Fin d → ℂ} (h : ∀ j, w623600 B (z j)) : w623600 (d * (B + 1)) (∑ j, z j) := by
  induction d with
  | zero => simpa using w412408 0
  | succ d k =>
    rw [Fin.sum_univ_succ]
    exact ((h 0).add (k fun j => h j.succ)).mono (le_of_eq (by push_cast; ring))

theorem w623600.trace {B B' r i : ℕ} {ω z : Fin r → ℂ} (hr : r ≤ B) (hi : i ≤ B) (h : ∀ j, w623600 B (ω j))
    (h' : ∀ j, w623600 B' (z j)) : w623600 (w764789 B B') (∑ j, ω j ^ i * z j) := by
  have pos {C : ℕ} : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have term (j : Fin r) : w623600 (B * B + B') (ω j ^ i * z j) := by
    have p := w623600.v227210 (d := i) fun _ => h j
    rw [Fin.prod_const] at p
    exact (p.mono (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi) pos)).mul (h' j)
  refine (w623600.v078602 term).mono ?_
  rw [w764789]
  push_cast
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hr) (by positivity)

theorem w397309 {K ι : Type} [Field K] [NumberField K] [Fintype ι] {i : K →+* ℂ} {x : ι → K}
    (h : ∀ l, w623600 B (i (x l))) : logHeight x ≤ Fintype.card ι * (B * finrank ℚ K) := by
  have join := v834990.w862901 (fun l => ![x l, 1]) fun _ => ⟨1, rfl⟩
  refine ((logHeight_comp_le (fun l : ι => (l, (0 : Fin 2))) _).trans join).trans ?_
  rw [← Finset.card_univ, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun l _ => (logHeight₁_eq_logHeight _).symm.trans_le (h l).w443546

end w595962
