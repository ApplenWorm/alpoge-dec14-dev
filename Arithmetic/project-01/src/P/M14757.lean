import P.M47429

noncomputable section
namespace w439130.V.w121505
open MvPolynomial
open w439130.w966260.w930355 (v721114 w526300)

namespace w643908

theorem w723486 {σ τ : Type} {X b : ℕ} {P : MvPolynomial σ ℤ} (h : v721114 X b P) {f : σ → τ}
    (hf : Function.Injective f) : v721114 X b (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  have : w526300 (rename f P) = w526300 P := by
    unfold w526300
    rw [support_rename_of_injective hf, Finset.sum_image fun x _ y _ hxy => Finsupp.mapDomain_injective hf hxy]
    exact Finset.sum_congr rfl fun m _ => by rw [coeff_rename_mapDomain f hf]
  exact this ▸ h.2

end w643908

theorem w993793 : w643908 := by
  intro F _ _ 𝒢 𝒢' ε a X L k he h
  classical
  let σ : Fin 𝒢.s ≃ Fin 𝒢'.s := Equiv.ofBijective ε.e ⟨ε.e.injective, he⟩
  have hs : 𝒢'.s = 𝒢.s := by simpa using (Fintype.card_congr σ).symm
  have w107972 : ∀ i, 𝒢'.z.val (𝒢'.T (σ i)) = algebraMap ℚ F (𝒢.z.val (𝒢.T i)) := fun i => by
    change 𝒢'.z.val (𝒢'.T (ε.e i)) = _
    rw [ε.coord]
    exact (ε.val _ (𝒢.mem i)).2
  have hcomp : 𝒢'.z.val ∘ 𝒢'.T = algebraMap ℚ F ∘ ((𝒢.z.val ∘ 𝒢.T) ∘ σ.symm) := by
    funext i'
    obtain ⟨i, rfl⟩ := σ.surjective i'
    simp [w107972]
  refine ⟨hs ▸ h.1, h.2.1, h.2.2.1, fun H hH w387345 h0 => ?_⟩
  have w837062 : rename σ.symm H ≠ 0 := fun h' =>
    hH (rename_injective _ σ.symm.injective (by rw [h', map_zero]))
  refine h.2.2.2 _ w837062 (w643908.w723486 w387345 σ.symm.injective) ?_
  apply (algebraMap ℚ F).injective
  rw [map_zero, aeval_rename, ← h0, hcomp]
  exact MvPolynomial.comp_aeval_apply _ (algebraMap ℚ F).toIntAlgHom H

end w439130.V.w121505
