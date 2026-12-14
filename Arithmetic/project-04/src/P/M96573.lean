import P.M10377

noncomputable section

namespace w439130.w705092.v651840

open w772194 (w566298 w316825 w095509 w823998)

namespace w961387

open MeasureTheory Set Filter Topology
open w772194 (v506607)
open scoped ContDiff

theorem w189907 (w292559 : w389590) (w344057 : w672570) {n : ℕ} {Y : Type} [MeasurableSpace Y]
    [TopologicalSpace Y] (C : w310941 Y n) (φ : Y → ℝ) (t : v506607 n → ℝ) (α : Y → v506607 n)
    (b : Y → ℂ) (O : Set (v506607 n)) (hC : C.w767388) (hφ : C.v374654 φ) (hO : IsOpen O)
    (w970075 : Convex ℝ O) (w699123 : O ⊆ C.base) (ht : w670651 O t) (hα : MemLp α 2 C.μ)
    (hb : MemLp b 2 C.μ) (w005232 : C.v556251 α)
    (w157548 : C.w609598 (fun x => Real.exp (-φ x) • α x) b) :
    Integrable (fun x => w316019 t (φ ∘ C.sec x) (C.p x) (α x) (b x)) C.μ ∧
      ∫ x, w316019 t (φ ∘ C.sec x) (C.p x) (α x) (b x) ∂C.μ ≤ 0 := by
  have := hC.borel
  have hG := w292559.germ n Y C hC
  have hM := w292559.mass n Y C hC
  set G : Y → ℝ := fun x => w316019 t (φ ∘ C.sec x) (C.p x) (α x) (b x) with w281082
  obtain ⟨d, σ, hsplit⟩ := hC.split O hO w970075 w699123
  have w291618 : ∀ j, Integrable G (C.μ.restrict (σ j '' O)) ∧
      ∫ x in σ j '' O, G x ∂C.μ ≤ 0 := by
    intro j
    have hS : C.w166675 O (σ j) := hsplit.1 j
    have heq : EqOn (fun ξ => w316019 t (φ ∘ σ j) ξ (α (σ j ξ)) (b (σ j ξ)))
        (fun ξ => G (σ j ξ)) O := by
      intro ξ hξ
      simp only [w281082]
      rw [hS.2.2.2 ξ hξ]
      exact ((w292559.second.w254452 n t t _ _ ξ _ _).1 EventuallyEq.rfl
        (((hG.w793227 O (σ j) hS).2 ξ hξ).fun_comp φ)).symm
    have w511682 : ContDiffOn ℝ ∞ (φ ∘ σ j) O := (hG.smooth ℝ φ hφ).2 O (σ j) hS
    have w041679 : MemLp (α ∘ σ j) 2 (volume.restrict O) :=
      ((hM.w793227 (v506607 n) O (σ j) α hS).2 2).1 (hα.restrict _)
    have w418262 : MemLp (b ∘ σ j) 2 (volume.restrict O) :=
      ((hM.w793227 ℂ O (σ j) b hS).2 2).1 (hb.restrict _)
    obtain ⟨hint, hle⟩ := w344057 n O (φ ∘ σ j) t (α ∘ σ j) (b ∘ σ j) hO w511682 ht w041679 w418262
      (w005232 O (σ j) hS) (w157548 O (σ j) hS)
    have hint' : IntegrableOn (fun ξ => G (σ j ξ)) O := hint.congr_fun heq hO.measurableSet
    refine ⟨?_, ?_⟩
    · rw [← memLp_one_iff_integrable, (hM.w793227 ℝ O (σ j) G hS).2 1, memLp_one_iff_integrable]
      exact hint'
    · rw [(hM.w793227 ℝ O (σ j) G hS).1, ← setIntegral_congr_fun hO.measurableSet heq]
      exact hle
  have w579418 : ∀ x, x ∉ C.p ⁻¹' O → G x = 0 := fun x hx =>
    (w292559.second.w254452 n t t _ (φ ∘ C.sec x) (C.p x) (α x) (b x)).2
      (fun h => hx (ht.2.2.1 h))
  have w328768 := hM.split O d σ hO hsplit
  have w153285 : IntegrableOn G (C.p ⁻¹' O) C.μ := by
    rw [IntegrableOn, w328768, integrable_finsetSum_measure]
    exact fun j _ => (w291618 j).1
  have hsupp : Function.support G ⊆ C.p ⁻¹' O := fun x hx => by
    by_contra h
    exact hx (w579418 x h)
  refine ⟨(integrableOn_iff_integrable_of_support_subset hsupp).1 w153285, ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero w579418, w328768,
    integral_finsetSum_measure fun j _ => (w291618 j).1]
  exact Finset.sum_nonpos fun j _ => (w291618 j).2

end w961387

theorem w961387 : w478634 := by
  intro w292559 part w344057 n Y _ _ C φ τ α b hC hφ hτ hα hb w005232 w157548
  obtain ⟨k, O, t, hO, rfl⟩ := part n C.base τ hC.isOpen hτ
  have hp := fun i => w439130.w705092.v651840.w961387.w189907 w292559 w344057 C φ (t i) α b (O i) hC
    hφ (hO i).1 (hO i).2.1 (hO i).2.2.1 (hO i).2.2.2 hα hb w005232 w157548
  have hsum : (fun x => w316019 (∑ i, t i) (φ ∘ C.sec x) (C.p x) (α x) (b x)) =
      fun x => ∑ i, w316019 (t i) (φ ∘ C.sec x) (C.p x) (α x) (b x) := by
    funext x
    exact w292559.second.w759458 n k t _ _ _ _ fun i =>
      ((hO i).2.2.2.1.contDiffAt).of_le (by simp)
  rw [hsum]
  refine ⟨MeasureTheory.integrable_finsetSum _ fun i _ => (hp i).1, ?_⟩
  rw [MeasureTheory.integral_finsetSum _ fun i _ => (hp i).1]
  exact Finset.sum_nonpos fun i _ => (hp i).2

end w439130.w705092.v651840
