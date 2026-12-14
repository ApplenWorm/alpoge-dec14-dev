import P.M22012

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857
open w772194 (v506607 w142498)

namespace w083442

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : w166840 X n}

theorem w792925 (fl : w458000) (hU : U.w169128) {f : X → ℂ} (hf : U.w418478 f) (h : ∀ x ∈ U.Ω, f x ≠ 0) :
    U.w418478 f⁻¹ := by
  have hsq : ∀ x, v728589 (fun _ : Fin 1 => f) x = ‖f x‖ ^ 2 := fun x => by simp [v728589, w142498]
  obtain ⟨a, C, hC, ha⟩ := w712994 fl hU (W := fun _ : Fin 1 => f) (fun _ => hf)
    fun x hx => by rw [hsq]; exact pow_pos (norm_pos_iff.2 (h x hx)) 2
  obtain ⟨b, C', -, hb⟩ := w229665 (F := fun _ : Fin 1 => f) fun _ => hf
  refine w323616 (w433509 hf.1 h) (a := a + b) (C := C * C') fun x hx => ?_
  have hpos : 0 < ‖f x‖ := norm_pos_iff.2 (h x hx)
  have h₁ := ha x hx
  rw [hsq] at h₁
  have hr := pow_nonneg (w622393 U.Δ (U.p x)) b
  rw [Pi.inv_apply, norm_inv, ← div_eq_mul_inv, div_le_iff₀ hpos, pow_add]
  calc v455516 U.Δ (U.p x) ^ a * v455516 U.Δ (U.p x) ^ b ≤ C * ‖f x‖ ^ 2 * v455516 U.Δ (U.p x) ^ b := by gcongr
    _ = C * (v455516 U.Δ (U.p x) ^ b * ‖f x‖) * ‖f x‖ := by ring
    _ ≤ C * C' * ‖f x‖ := by gcongr; exact hb 0 x hx

theorem w656248 : U.w026923 0 :=
  ⟨1, fun _ _ => 1, fun _ => w268897 1, fun x _ => by simp [v728589, w142498]⟩

theorem w171216 : U.w026923 U.α := by
  have hsq : ∀ x, v728589 (Fin.cons (fun _ => 1) fun i x => U.p x i : Fin (n + 1) → X → ℂ) x = 1 + w142498 (U.p x) :=
    fun x => by simp [v728589, w142498, Fin.sum_univ_succ]
  refine ⟨n + 1, Fin.cons (fun _ => 1) fun i x => U.p x i, fun i => ?_, fun x _ => ?_⟩
  · refine Fin.cases (w268897 1) (fun j => ?_) i
    simpa using w113339 (U := U) (MvPolynomial.X j)
  · rw [hsq]
    exact ⟨w754003 _, rfl⟩

theorem w686112 {B B' : X → ℝ} (hB : U.w026923 B) (hB' : U.w026923 B') : U.w026923 (B + B') := by
  obtain ⟨r, W, hW, h⟩ := hB
  obtain ⟨r', W', hW', h'⟩ := hB'
  refine ⟨r * r', fun k x => W (finProdFinEquiv.symm k).1 x * W' (finProdFinEquiv.symm k).2 x,
    fun k => w234660 (hW _) (hW' _), fun x hx => ?_⟩
  have hsq : v728589 (fun k x => W (finProdFinEquiv.symm k).1 x * W' (finProdFinEquiv.symm k).2 x) x =
      v728589 W x * v728589 W' x := by
    simp only [v728589, w142498, norm_mul, mul_pow]
    rw [finProdFinEquiv.symm.sum_comp fun p : Fin r × Fin r' => ‖W p.1 x‖ ^ 2 * ‖W' p.2 x‖ ^ 2,
      Fintype.sum_prod_type, Finset.sum_mul_sum]
  rw [hsq, Real.log_mul (h x hx).1.ne' (h' x hx).1.ne', Pi.add_apply, (h x hx).2, (h' x hx).2]
  exact ⟨mul_pos (h x hx).1 (h' x hx).1, rfl⟩

end w083442

end w439130.w705092.v776857
