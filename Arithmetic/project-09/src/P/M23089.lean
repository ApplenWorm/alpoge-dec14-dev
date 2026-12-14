module
public import P.M94209

@[expose] public section

noncomputable section

namespace w439130.v861911.w063824

open MvPolynomial Module

variable {K : Type} [Field K] {q N : ℕ}

private theorem v782885 : Function.Injective (w420116.v896921 (q := q) (N := N)) := by
  intro μ ν h
  apply Subtype.ext
  funext i
  apply Fin.ext
  simpa [w420116.v896921] using DFunLike.congr_fun h i

private theorem w338247 (μ : w420116 q N) : μ.v896921.degree = N := by
  rw [Finsupp.degree_eq_sum]
  simpa [w420116.v896921] using μ.2

private def w084059 : MvPolynomial (Fin q) K →ₗ[K] (w420116 q N → K) :=
  LinearMap.pi fun μ => lcoeff K μ.v896921

private theorem w724691 (g : MvPolynomial (Fin q) K) (μ : w420116 q N) :
    w084059 g μ = g.coeff μ.v896921 := rfl

private theorem w261796 (c : w420116 q N → K) :
    ∃ g : MvPolynomial (Fin q) K, g.IsHomogeneous N ∧ w084059 g = c := by
  classical
  refine ⟨∑ μ, monomial μ.v896921 (c μ), ?_, ?_⟩
  · exact IsHomogeneous.sum _ _ _ fun μ _ => isHomogeneous_monomial _ (w338247 μ)
  · funext ν
    simp only [w724691, coeff_sum, coeff_monomial]
    rw [Finset.sum_eq_single ν]
    · simp
    · intro μ _ hμ
      rw [ite_eq_right_iff]
      exact fun h => absurd (v782885 h) hμ
    · simp

private theorem w789219 {β : Type} (e : β → MvPolynomial (Fin q) K)
    (he : ∀ g : MvPolynomial (Fin q) K, g.IsHomogeneous N → g ∈ Submodule.span K (Set.range e)) :
    Submodule.span K (Set.range fun b => w084059 (N := N) (e b)) = ⊤ := by
  refine eq_top_iff.2 fun c _ => ?_
  obtain ⟨g, hg, rfl⟩ := w261796 c
  have := Submodule.mem_map_of_mem (f := w084059 (N := N)) (he g hg)
  rwa [Submodule.map_span, ← Set.range_comp] at this

theorem w733176 : w259326 := by
  intro K _ q N β e _ he
  classical
  obtain ⟨s, hs, w477261, hli⟩ := exists_linearIndependent K (Set.range fun b => w084059 (N := N) (e b))
  have : Finite s := hli.finite
  let _ := Fintype.ofFinite s
  have hcard : Fintype.card (w420116 q N) = Fintype.card s := by
    have h := finrank_span_eq_card hli
    rw [Subtype.range_coe, w477261, w789219 e he, finrank_top, Module.finrank_fintype_fun_eq_card] at h
    exact h
  let σ := Fintype.equivOfCardEq hcard
  choose w996693 w829616 using fun k => hs (σ k).2
  refine ⟨w996693, ?_⟩
  have hcols : LinearIndependent K (w996708 (e ∘ w996693)).col := by
    have hcol : (w996708 (e ∘ w996693)).col = Subtype.val ∘ σ := by
      funext k μ
      rw [Function.comp_apply, ← w829616 k]
      rfl
    rw [hcol]
    exact hli.comp σ σ.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_cols_iff_isUnit.1 hcols)).ne_zero

end w439130.v861911.w063824
