import Mathlib
import P.M17387
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w228282.w468798.w271790
open Matrix Complex Filter Topology Metric w810138 w810138.w468798
variable {G g r : ℕ}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {l m n : Type} {x : E}
def v074069 (f : E → Matrix m n ℂ) (x : E) : Prop := ∀ i j, AnalyticAt ℝ (fun y => f y i j) x
theorem v074069.mul [Fintype m] {f : E → Matrix l m ℂ} {k : E → Matrix m n ℂ} (h : v074069 f x) (h' : v074069 k x) :
    v074069 (fun y => f y * k y) x := fun i j => by
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun a _ => (h i a).mul (h' a j)
variable [Fintype n] [DecidableEq n] {f : E → Matrix n n ℂ}
theorem v074069.det (h : v074069 f x) : AnalyticAt ℝ (fun y => (f y).det) x := by
  simp only [det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => h _ _)
theorem v074069.v308409 (h : v074069 f x) (h0 : (f x).det ≠ 0) : v074069 (fun y => (f y)⁻¹) x := fun i j => by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, adjugate_apply, smul_eq_mul]
  refine (h.det.inv h0).mul (v074069.det (f := fun y => (f y).updateRow j (Pi.single i 1)) fun a b => ?_)
  simp only [updateRow_apply]
  split_ifs
  exacts [analyticAt_const, h a b]
theorem v074069.v957874 (h : v074069 f x) (φ : Matrix n n ℂ →ₗ[ℂ] ℂ) (c : Matrix n n ℂ) : AnalyticAt ℝ (fun y => φ (f y - c)) x :=
  (((LinearMap.toContinuousLinearMap (φ ∘ₗ (Matrix.ofLinearEquiv ℂ).toLinearMap)).restrictScalars ℝ).analyticAt _).comp
    (AnalyticAt.pi fun i => AnalyticAt.pi fun j => (h i j).sub (analyticAt_const (v := c i j)))
end

theorem w741827 (x : w541248 G) : v074069 (fun y => w073643 (sym y)) x := by
  rintro (i | i) j
  · simp only [w073643, fromRows_apply_inl, w456295]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : w612121 G => ℂ) _).analyticAt x
  · exact analyticAt_const (v := (1 : w300491 G) i j)
theorem w964353 (w258653 : w781981) {x : w541248 (g + r)} (hx : sym x ∈ w982834 g r) : v074069 (fun y => w779923 (sym y)) x := by
  have h : v074069 (fun y : w541248 (g + r) => w676138 (sym y)) x := by
    rintro i (j | j)
    · exact w741827 x i j
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
        simp only [w676138, fromCols_apply_inr, of_apply, Fin.addCases_left, Fin.addCases_right]
      · exact AnalyticAt.comp (g := conjCLE) (conjCLE.analyticAt _) (w741827 x i (Fin.castAdd r j))
      · exact analyticAt_const
  have h' : v074069 (fun _ : w541248 (g + r) => (fromBlocks (I • 1) 0 0 (-I • 1) : v460876 (g + r) ℂ)) x := fun _ _ => analyticAt_const
  unfold w779923
  exact v074069.mul (v074069.mul h h') (v074069.v308409 h (w258653 g r _ hx).1)

theorem w514414 : w289560 := by
  intro _ c2 w258653 _ g r 𝔩 T
  have k := Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (w228282.v015092 𝔩)
  refine ⟨fun d e _ _ h S Γ H ⟨w579066, σ, h1, h2⟩ q hq => ⟨H.mem q hq, (k _).1 fun φ hφ => ?_⟩,
    fun α Δ h1 h2 h3 u hu h4 t ht => ⟨h3 t ht, (k _).1 fun φ hφ => ?_⟩⟩
  · exact c2 _ d e h S Γ H.w511153 H.conn.2 (fun p => φ (w779923 (sym p.2.1) - w779923 T)) (fun p hp =>
      AnalyticAt.comp (f := fun p : w052118 (g + r) d e => p.2.1) ((w964353 w258653 (H.mem p hp)).v957874 φ _)
        (analyticAt_fst.comp analyticAt_snd)) ⟨w579066, σ, h1, h2.mono fun w hw => ⟨hw.1, (k _).2 hw.2.2 φ hφ⟩⟩ q hq
  · exact AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (𝕜 := ℝ) (f := fun t => φ (w779923 (sym (α t)) - w779923 T))
      (fun s hs => ((w964353 w258653 (h3 s hs)).v957874 φ _).comp (h2 s hs).restrictScalars) h1 hu
      (h4.mono fun s hs => (k _).2 hs.2 φ hφ) ht

theorem v407895 (T T' : w300491 G) : w805591 T * w073643 T' = T' - T := by
  rw [w805591, w073643, fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_one, sub_eq_add_neg]
theorem w292243 {T : w300491 (g + r)} (h : (w676138 T).det ≠ 0) : w805591 T * w779923 T = -I • w805591 T := by
  have e : w805591 T * w676138 T * (fromBlocks (I • 1) 0 0 (-I • 1) : v460876 (g + r) ℂ) = -I • (w805591 T * w676138 T) := by
    rw [w676138, mul_fromCols, v407895, sub_self, fromCols_mul_fromBlocks]
    ext i (j | j) <;> simp
  rw [w779923, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e, Matrix.smul_mul, mul_nonsing_inv_cancel_right _ _ h.isUnit]

theorem w649024 : w366205 := by
  intro _ w258653 _ g r 𝔩 α hα h
  have h0 := h.self_of_nhds.1
  have hs : Continuous (sym : w541248 (g + r) → _) := continuous_matrix fun i j => by
    simp only [w456295]; exact continuous_apply _
  have t1 := (hs.tendsto _).comp (hasDerivAt_iff_tendsto_slope_zero.1 hα.differentiableAt.hasDerivAt)
  have t2 : Tendsto (fun t => w779923 (sym (α t))) (𝓝[≠] 0) (𝓝 (w779923 (sym (α 0)))) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
      (w964353 w258653 h0 i j).continuousAt.tendsto.comp hα.continuousAt)
  have hc : Continuous fun p : v460876 (g + r) ℂ × w300491 (g + r) => (2 * I) • p.2 -
      w805591 (sym (α 0)) * (p.1 - w779923 (sym (α 0))) * (fromRows (1 : w300491 (g + r)) (0 : w300491 (g + r)) * p.2) := by
    have c1 : Continuous fun p : v460876 (g + r) ℂ × w300491 (g + r) => (2 * I) • p.2 := continuous_snd.const_smul (2 * I)
    have c2 : Continuous fun p : v460876 (g + r) ℂ × w300491 (g + r) => p.1 - w779923 (sym (α 0)) := continuous_fst.sub continuous_const
    exact c1.sub (((continuous_const (y := w805591 (sym (α 0)))).matrix_mul c2).matrix_mul
      ((continuous_const (y := fromRows (1 : w300491 (g + r)) (0 : w300491 (g + r)))).matrix_mul continuous_snd))
  have := (w481299 𝔩 (sym (α 0))).closed_of_finiteDimensional.mem_of_tendsto ((hc.tendsto _).comp (t2.prodMk_nhds t1)) (by
    filter_upwards [nhdsWithin_le_nhds h] with t ht
    have a1 : w805591 (sym (α 0)) * (w779923 (sym (α t)) - w779923 (sym (α 0))) * w073643 (sym (α 0)) ∈ w481299 𝔩 (sym (α 0)) := by
      refine Submodule.span_induction (p := fun A _ => w805591 (sym (α 0)) * A * w073643 (sym (α 0)) ∈ w481299 𝔩 (sym (α 0)))
        ?_ (by simp) (fun a b _ _ ha hb => ?_) (fun c a _ ha => ?_) ht.2
      · rintro _ ⟨A, hA, rfl⟩; exact Submodule.subset_span ⟨A, hA, rfl⟩
      · rw [Matrix.mul_add, Matrix.add_mul]; exact add_mem ha hb
      · rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ c ha
    have a2 : w779923 (sym (α t)) * w073643 (sym (α t)) = I • w073643 (sym (α t)) := (((w258653 g r _ ht.1).2.1 _).2 rfl).1
    have a3 : sym (t⁻¹ • (α (0 + t) - α 0)) = t⁻¹ • (sym (α t) - sym (α 0)) := by ext i j; simp [w456295]
    have w560602 : fromRows (1 : w300491 (g + r)) (0 : w300491 (g + r)) * (sym (α t) - sym (α 0)) = w073643 (sym (α t)) - w073643 (sym (α 0)) := by
      rw [fromRows_mul]; ext (i | i) j <;> simp [w073643]
    have w531508 : w805591 (sym (α 0)) * (w779923 (sym (α t)) - w779923 (sym (α 0))) * w073643 (sym (α t)) = (2 * I) • (sym (α t) - sym (α 0)) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, a2, w292243 (w258653 g r _ h0).1, Matrix.mul_smul, Matrix.smul_mul, v407895]
      module
    simp only [Function.comp_apply]
    rw [a3, Matrix.mul_smul, Matrix.mul_smul, w560602, Matrix.mul_sub _ (w073643 _), w531508, smul_comm (2 * I), ← smul_sub, sub_sub_cancel]
    exact Submodule.smul_mem _ _ a1)
  simp only [sub_self, Matrix.mul_zero, Matrix.zero_mul, sub_zero] at this
  exact (Submodule.smul_mem_iff _ (mul_ne_zero two_ne_zero I_ne_zero)).1 this

end w228282.w468798.w271790
