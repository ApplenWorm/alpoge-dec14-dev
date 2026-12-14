import P.M25782

noncomputable section

open Set Filter Topology Metric Polynomial

namespace w439130.w705092.w303889.w027204
open v776857
open w772194 (v506607 w142498)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {P : E → ℂ[X]} {ξ : E}

theorem w728820 {Y : ℂ} (hP : AnalyticAt ℂ (fun v : E × ℂ => (P v.1).eval v.2) (ξ, Y))
    (hs : (P ξ).Separable) (hY : (P ξ).IsRoot Y) :
    ∃ g : E → ℂ, AnalyticAt ℂ g ξ ∧ g ξ = Y ∧ ∀ᶠ ζ in 𝓝 ξ, (P ζ).IsRoot (g ζ) := by
  have hf : ContDiffAt ℂ ⊤ (fun v : E × ℂ => (P v.1).eval v.2) (ξ, Y) := hP.contDiffAt
  have hc : (derivative (P ξ)).eval Y ≠ 0 := hs.eval₂_derivative_ne_zero (RingHom.id ℂ) hY
  have h₁ := ((hf.differentiableAt (by simp)).hasFDerivAt).comp Y (hasFDerivAt_prodMk_right ξ Y)
  have hi : (fderiv ℂ (fun v : E × ℂ => (P v.1).eval v.2) (ξ, Y) ∘L .inr ℂ E ℂ).IsInvertible :=
    ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hc), by
      rw [h₁.unique ((P ξ).hasDerivAt Y).hasFDerivAt]
      ext
      simp⟩
  refine ⟨hf.implicitFunction (by simp) hi, (hf.contDiffAt_implicitFunction _ hi).analyticAt,
    hf.implicitFunction_apply_self _ hi, ?_⟩
  filter_upwards [hf.eventually_apply_implicitFunction (by simp) hi] with ζ hζ using hζ.trans hY

theorem w543464 {k : ℕ} (hP : ∀ Y, AnalyticAt ℂ (fun v : E × ℂ => (P v.1).eval v.2) (ξ, Y))
    (hm : ∀ ζ, (P ζ).Monic) (hd : ∀ ζ, (P ζ).natDegree = k) (hs : (P ξ).Separable) :
    ∃ g : Fin k → E → ℂ, (∀ j, AnalyticAt ℂ (g j) ξ) ∧
      ∀ᶠ ζ in 𝓝 ξ, BijOn (fun j => g j ζ) univ {Y | (P ζ).IsRoot Y} := by
  classical
  have hcard : (P ξ).roots.toFinset.card = k := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hs), ← hd ξ, (IsAlgClosed.splits (P ξ)).natDegree_eq_card_roots]
  let e := (Finset.equivFinOfCardEq hcard).symm
  choose g hg w112245 w432456 using fun j : Fin k => w728820 (hP (e j)) hs
    ((mem_roots (hm ξ).ne_zero).1 (Multiset.mem_toFinset.1 (e j).2))
  have w713276 : ∀ᶠ ζ in 𝓝 ξ, ∀ i j, i ≠ j → g i ζ ≠ g j ζ := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => eventually_imp_distrib_left.2 fun hij => ?_
    exact ((hg i).continuousAt.prodMk (hg j).continuousAt).eventually (isOpen_ne_fun continuous_fst continuous_snd
      |>.mem_nhds fun h => hij (e.injective (Subtype.ext ((w112245 i).symm.trans (Eq.trans h (w112245 j))))))
  refine ⟨g, hg, ?_⟩
  filter_upwards [eventually_all.2 w432456, w713276] with ζ h₁ h₂
  have hinj : Function.Injective fun j => g j ζ := fun i j h => by_contra fun hij => h₂ i j hij h
  refine ⟨fun j _ => h₁ j, hinj.injOn, fun Y hY => ?_⟩
  have hsub : Finset.univ.image (fun j => g j ζ) ⊆ (P ζ).roots.toFinset := by
    refine Finset.image_subset_iff.2 fun j _ => Multiset.mem_toFinset.2 ((mem_roots (hm ζ).ne_zero).2 (h₁ j))
  have heq := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, ← hd ζ]
    exact (Multiset.toFinset_card_le _).trans (card_roots' _))
  obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (heq ▸ Multiset.mem_toFinset.2 ((mem_roots (hm ζ).ne_zero).2 hY))
  exact ⟨j, mem_univ j, hj⟩

end w439130.w705092.w303889.w027204
