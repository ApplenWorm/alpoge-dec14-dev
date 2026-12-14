import P.M48746

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w742786
open w541206

theorem w278811 (w691979 : w615724) {ι A : Type} [CommRing A] [Algebra ℂ A] [Countable ι] (e : Module.Basis ι ℂ A)
    (ψ : A) (hψ : ∀ y : A, ∃ p : ℂ[X][X], p.Monic ∧ p.eval₂ (aeval ψ : ℂ[X] →ₐ[ℂ] A).toRingHom y = 0)
    (s : Finset ι) (i₀ : ι) : ∃ a : s → ℂ, ∀ (x x' : A →ₐ[ℂ] ℂ) (m n δ : ℕ),
      Module.rank ℂ (A ⧸ RingHom.ker x ^ m * RingHom.ker x' ^ n) = (δ + 1 : ℕ) → ({x, x'} : Set _).ncard < δ →
      Subalgebra.toSubmodule (w598649 (RingHom.ker x ^ m * RingHom.ker x' ^ n)) ⊔ Submodule.span ℂ (e '' s) = ⊤ →
      ∀ β : ℂ, e i₀ + ∑ i : s, a i • e i - algebraMap ℂ A β ∉ RingHom.ker x ^ m * RingHom.ker x' ^ n := by
  obtain ⟨K₀, hK, h₁, hm, hS⟩ := w117648 e ψ hψ
  obtain ⟨a, ha⟩ := w541597 K₀ hK s
  refine ⟨a, fun x x' m n δ hr hδ hsup β hβ => ?_⟩
  obtain ⟨K₁, w592256, hx⟩ := hS {x, x'} (toFinite _)
  have hle : ∀ y, w731894 e K₀ y → w731894 e K₁.toSubfield y := fun y hy i => K₁.algebraMap_mem ⟨_, hy i⟩
  have w477261 := w216144 (hle _ h₁) (w723491 (hle _ h₁) (fun i j => hle _ (hm i j))
    x x' (hx x (by simp)) (hx x' (by simp)) m n)
  refine w691979 ι A e K₀ K₁ {w | w ∈ w598649 (RingHom.ker x ^ m * RingHom.ker x' ^ n) ∧ w731894 e K₁.toSubfield w}
    s i₀ a δ ha (fun w hw => hw.2) (w592256.trans_lt (by exact_mod_cast hδ))
    (by rw [w477261, w676006 hr]) (by rw [w477261, hsup]) ?_
  rw [w477261]
  exact w931103.2 ⟨β, hβ⟩

end w439130.w705092.w742786
