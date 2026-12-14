import P.M70914
import P.M13587

namespace w439130.w902588.v878938

open Module TensorProduct
open scoped NNReal Classical

theorem w462132 : w255077 := by
  intro cl hK w194282 k F _ _ _ _ X b i hg
  have w455624 : (2 : ℤ) ≤ w236986 k F := by exact_mod_cast hg
  have : FiniteDimensional k (X.R b 0) := cl.w581873 k F _
  have : Module.Free k (X.R b 0) := Module.Free.of_divisionRing _ _
  let w477336 := Module.finBasis k (X.R b 0)
  let M0 : Submodule F (F ⊗[k] F) := Submodule.span F (Set.range fun m => (1 : F) ⊗ₜ[k] (w477336 m : F))
  have w646646 : FiniteDimensional F M0 := FiniteDimensional.span_of_finite F (Set.finite_range _)
  have w813849 : ∀ q ∈ X.R b 0, (1 : F) ⊗ₜ[k] q ∈ M0 := by
    intro q hq
    have hq' : (⟨q, hq⟩ : X.R b 0) ∈ Submodule.span k (Set.range w477336) := by
      rw [w477336.span_eq]
      exact Submodule.mem_top
    have w477261 := Submodule.mem_map_of_mem (f := (TensorProduct.mk k F F 1).comp (X.R b 0).subtype) hq'
    rw [Submodule.map_span, ← Set.range_comp] at w477261
    exact Submodule.span_le_restrictScalars k F _ w477261
  set W : Submodule k (F ⊗[k] F) := box ⊤ (X.R b 0) ⊓ w684590 X.D i with hW
  have w550440 : ∀ e ∈ W, e ∈ M0 := by
    intro e he
    refine w866021 (p := fun e => e ∈ M0) (fun u _ q hq => ?_) (fun s t hs ht => M0.add_mem hs ht) he.1
    have : u ⊗ₜ[k] q = u • ((1 : F) ⊗ₜ[k] q) := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [this]
    exact M0.smul_mem u (w813849 q hq)
  let N : Submodule F (F ⊗[k] F) := Submodule.span F (W : Set (F ⊗[k] F))
  have hNM : N ≤ M0 := Submodule.span_le.2 w550440
  have : FiniteDimensional F N := Submodule.finiteDimensional_of_le hNM
  have : Module.Free F N := Module.Free.of_divisionRing _ _
  have w219913 : ∀ x ∈ N, x ∈ W := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => exact W.zero_mem
    | add x y _ _ hx hy => exact W.add_mem hx hy
    | smul f x _ hx => exact ⟨w358816 (fun g _ => Submodule.mem_top) hx.1, w119205 f hx.2⟩
  let bN := Module.finBasis F N
  choose r u q hui w751579 w459517 w255358 hsum using fun j => w194282 k F F ⊤ (X.R b 0) (bN j : F ⊗[k] F) (w219913 _ (bN j).2).1
  let w465394 : v211053 k F := ∑ x : (Σ j, Fin (r j)), Finsupp.mapRange (fun z : ℤ => |z|) abs_zero (v964276 k (u x.1 x.2))
  have w076856 : ∀ (x : Σ j, Fin (r j)) Q, |v964276 k (u x.1 x.2) Q| ≤ w465394 Q := by
    intro x Q
    have hQ : w465394 Q = ∑ y : (Σ j, Fin (r j)), |v964276 k (u y.1 y.2) Q| := by
      simp only [w465394, Finsupp.finset_sum_apply, Finsupp.mapRange_apply]
    rw [hQ]
    exact Finset.single_le_sum (f := fun y : (Σ j, Fin (r j)) => |v964276 k (u y.1 y.2) Q|)
      (fun y _ => abs_nonneg _) (Finset.mem_univ x)
  have w972592 : ∀ x : (Σ j, Fin (r j)), u x.1 x.2 ∈ w169090 k w465394 := by
    intro x
    rw [cl.w335429]
    intro Q
    by_cases h0 : u x.1 x.2 = 0
    · rw [h0]
      exact Q.w919951 _
    · refine Or.inr ?_
      have h1 := w076856 x Q
      rw [v432712 cl.w907986 h0] at h1
      linarith [neg_abs_le (Q.v121985 (u x.1 x.2))]
  refine ⟨max 0 (w465394.v957260 + w236986 k F), fun a ha e he => ?_⟩
  have ha0 : 0 ≤ a := le_trans (le_max_left _ _) ha
  have w350689 : w465394.v957260 + w236986 k F ≤ a := le_trans (le_max_right _ _) ha
  obtain ⟨η, hη, w458178⟩ := ((hK k F X).2 (a • X.K - w465394)).2.2.2.1 (by
    rw [w670036, w706039, cl.w350606 k F X]
    nlinarith [mul_nonneg ha0 (by linarith : (0 : ℤ) ≤ w236986 k F - 2)])
  have w962639 : ∀ j, (bN j : F ⊗[k] F) ∈ Submodule.span F (w744042 X a b i : Set (F ⊗[k] F)) := by
    intro j
    have hw : η • (bN j : F ⊗[k] F) ∈ w744042 X a b i := by
      refine ⟨?_, w119205 η (w219913 _ (bN j).2).2⟩
      rw [hsum j, Finset.smul_sum]
      refine Submodule.sum_mem _ fun l _ => ?_
      rw [TensorProduct.smul_tmul', smul_eq_mul]
      refine w343672 ?_ (w255358 j l)
      have := ((hK k F X).2 (a • X.K - w465394)).2.1 w465394 η hη (u j l) (w972592 ⟨j, l⟩)
      simpa [Frame.R] using this
    have := Submodule.smul_mem (Submodule.span F (w744042 X a b i : Set (F ⊗[k] F))) η⁻¹ (Submodule.subset_span hw)
    rwa [smul_smul, inv_mul_cancel₀ w458178, one_smul] at this
  have heN : e ∈ N := Submodule.subset_span he
  have hb : (⟨e, heN⟩ : N) ∈ Submodule.span F (Set.range bN) := by
    rw [bN.span_eq]
    exact Submodule.mem_top
  have w428092 := Submodule.mem_map_of_mem (f := N.subtype) hb
  rw [Submodule.map_span, ← Set.range_comp] at w428092
  exact Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact w962639 j) w428092

end w439130.w902588.v878938
