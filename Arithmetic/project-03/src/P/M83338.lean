module
public import P.M00354

public section

noncomputable section

universe u

namespace w439130.w611278.v100749

open Matrix

variable {R R' m n : Type*} [CommRing R] [CommRing R'] [Finite m] [Fintype n]

private theorem w151832 (f : R →+* R') (M : Matrix m n R) (𝔞 : Ideal R)
    (h : ∀ v : m → R, (∃ u, M *ᵥ u = v) ↔ ∀ k, v k ∈ 𝔞) (v : m → R') :
    (∃ u, M.map f *ᵥ u = v) ↔ ∀ k, v k ∈ 𝔞.map f := by
  classical
  have := Fintype.ofFinite m
  constructor
  · rintro ⟨u, rfl⟩ k
    have hcol : ∀ l, M k l ∈ 𝔞 := fun l => (h (M.col l)).1 ⟨_, mulVec_single_one M l⟩ k
    simp only [mulVec, dotProduct, map_apply]
    exact Ideal.sum_mem _ fun l _ => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem f (hcol l))
  · intro w573381
    let P := LinearMap.range (M.map f).mulVecLin
    have w240005 (k : m) : 𝔞.map f ≤ P.comap (LinearMap.single R' (fun _ : m => R') k) := by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      obtain ⟨u, hu⟩ := (h (Pi.single k a)).2 fun k' => by
        rcases eq_or_ne k' k with rfl | hk
        · simpa using ha
        · simp [hk, 𝔞.zero_mem]
      refine ⟨f ∘ u, funext fun i => ?_⟩
      rw [mulVecLin_apply, ← RingHom.map_mulVec, hu]
      rcases eq_or_ne i k with rfl | hi
      · simp
      · simp [hi]
    obtain ⟨u, hu⟩ : v ∈ P := by
      rw [← Finset.univ_sum_single v]
      exact Submodule.sum_mem _ fun k _ => w240005 k (w573381 k)
    exact ⟨u, hu⟩

theorem w772016 : w895006.{u} :=
  fun _ _ _ _ _ φ C 𝔞 h => w151832 (MvPolynomial.map φ) (C.diff 0) 𝔞 h

end w439130.w611278.v100749
