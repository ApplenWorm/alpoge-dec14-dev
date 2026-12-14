import P.M37953

noncomputable section

open Matrix w439130.w772194 w439130.w772194.w365574

namespace w439130.w772194.v795747.w998062

private lemma w658918 {c P : ℕ} (W : Submodule ℂ (v506607 P)) (hW : Module.finrank ℂ W = c + 1) :
    ∃ s : Fin (c + 1) → v506607 P, LinearIndependent ℂ s ∧ (∀ i, s i ∈ W) ∧
      Submodule.span ℂ (Set.range s) = W := by
  let b := Module.finBasisOfFinrankEq ℂ W hW
  refine ⟨fun i => (b i : v506607 P), b.linearIndependent.map' W.subtype (Submodule.ker_subtype W),
    fun i => (b i).2, ?_⟩
  have h : Set.range (fun i => (b i : v506607 P)) = W.subtype '' Set.range b := by
    rw [← Set.range_comp]; rfl
  rw [h, Submodule.span_image, b.span_eq, Submodule.map_top, Submodule.range_subtype]

theorem w291925 {c P : ℕ} (W : Submodule ℂ (v506607 P)) (hW : Module.finrank ℂ W = c + 1) :
    ∃ s : Fin (c + 1) → v506607 P, Submodule.span ℂ (Set.range s) = W := by
  obtain ⟨s, -, -, hs⟩ := w658918 W hW
  exact ⟨s, hs⟩

theorem w344349 {c R P : ℕ} (V : Fin R → v506607 P)
    (hV : Module.finrank ℂ (Submodule.span ℂ (Set.range V)) = c + 1) :
    ∃ p : (Fin (c + 1) → Fin R) × (Fin (c + 1) → Fin P), (Matrix.of fun a b => V (p.1 a) (p.2 b)).det ≠ 0 := by
  obtain ⟨s, hli, w217322, -⟩ := w658918 _ hV
  choose lam w605702 using fun a => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (w217322 a)
  obtain ⟨β, hβ⟩ := w379107 s hli
  by_contra w264725
  simp only [not_exists, not_not] at w264725
  apply hβ
  have hM : (Matrix.of fun a b => s a (β b)) = Matrix.of lam * Matrix.of (fun i b => V i (β b)) := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.of_apply]
    rw [← w605702 a]
    simp [Finset.sum_apply]
  rw [hM, ← Matrix.det_transpose, Matrix.transpose_mul, w932788]
  refine Finset.sum_eq_zero fun p _ => ?_
  have h : (Matrix.of fun a b => (Matrix.of (fun i b => V i (β b)))ᵀ a (p b)) =
      (Matrix.of fun a b => V (p a) (β b))ᵀ := by
    ext a b; simp
  rw [h, Matrix.det_transpose, show (Matrix.of fun a b => V (p a) (β b)).det = 0 from w264725 (p, β), mul_zero]

theorem w398420 {c P : ℕ} (W : Submodule ℂ (v506607 P)) (hW : Module.finrank ℂ W = c + 1)
    (a e : v506607 P) (he : e ∈ W) (hae : a ⬝ᵥ e = 1) :
    ∃ f : Fin c → v506607 P, LinearIndependent ℂ f ∧ ∀ j, f j ∈ W ∧ a ⬝ᵥ f j = 0 := by
  let φ : W →ₗ[ℂ] ℂ :=
    { toFun := fun w => a ⬝ᵥ (w : v506607 P)
      map_add' := fun x y => by simp [dotProduct_add]
      map_smul' := fun r x => by simp [dotProduct_smul] }
  have hrange : LinearMap.range φ = ⊤ := by
    refine eq_top_iff.2 fun t _ => ⟨t • ⟨e, he⟩, ?_⟩
    simp [φ, dotProduct_smul, hae]
  have hk : Module.finrank ℂ (LinearMap.ker φ) = c := by
    have h := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrange, finrank_top, Module.finrank_self, hW] at h
    omega
  let b := Module.finBasisOfFinrankEq ℂ (LinearMap.ker φ) hk
  refine ⟨fun j => ((b j : W) : v506607 P), ?_, fun j => ⟨(b j : W).2, ?_⟩⟩
  · exact (b.linearIndependent.map' (LinearMap.ker φ).subtype (Submodule.ker_subtype _)).map' W.subtype
      (Submodule.ker_subtype W)
  · have h := (b j).2
    rw [LinearMap.mem_ker] at h
    exact h

end w439130.w772194.v795747.w998062
