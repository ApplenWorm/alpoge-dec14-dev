import P.M63483
import P.M18480
import P.M61226

namespace w439130.v274497
open MvPolynomial w439130.V w439130.V.v817492 w724930

theorem w761599 : w679797 := by
  intro k _ _ d g e N 𝓛 c a v ξ he w135836 hg hS w573381 hξ ha
  have hr : 𝓛.s + v301926 𝓛 a ξ ≤ d + N + 1 := by
    have h1 : Fintype.card (w286111 𝓛) = d - 𝓛.s := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_map, Finset.card_univ, Fintype.card_fin,
        Fintype.card_fin]
    have h2 : 𝓛.s ≤ d := by simpa using Finset.card_le_univ (Finset.univ.map 𝓛.e)
    have h3 : Fintype.card (w689974 a ξ) ≤ N := by
      simpa using Fintype.card_le_of_injective _ (Subtype.val_injective (p := fun i => aeval a (ξ i) ≠ 0))
    simp only [v301926, v262029, Fintype.card_sum, Fintype.card_unit]
    omega
  have hT : ∀ j : Fin 𝓛.s, j ∈ Finset.univ.map (w213036 𝓛 a ξ).e := fun j =>
    Finset.mem_map_of_mem (w213036 𝓛 a ξ).e (Finset.mem_univ j)
  refine ⟨v301926 𝓛 a ξ, w213036 𝓛 a ξ, c, v779970 𝓛 a ξ, v466447 𝓛 a ξ v, v466447 𝓛 a ξ v,
    fun z => .inr ((v842903 𝓛 a ξ).symm (.inr (.inr z))), Fintype.card_pos_iff.2 ⟨.inr (.inl ())⟩, hr, rfl,
    w661206 𝓛 a ξ hg w135836 hξ, rfl, ?_, rfl, fun z => ⟨by simp [v779970, w540482], fun j => by
      simp [v466447, w343261]⟩, w463871 𝓛 a ξ he hξ⟩
  exact
    { ne_zero := w971493 ξ ha
      zero := fun i => w793412 ξ c hS (v842903 𝓛 a ξ i)
      w746881 := w529305 ξ c hS
      etale := ⟨fun i hi => absurd (hT i) hi, fun w hw _ => funext fun l => hw l (hT l)⟩
      dual := fun i j => rfl
      tangent := fun i m => w296093 ξ c w573381 i (v842903 𝓛 a ξ m)
      w108307 := fun i j => rfl
      w717806 := fun i => ⟨fun m => w296093 ξ c w573381 i (v842903 𝓛 a ξ m),
        fun j hj => absurd (hT j) hj⟩ }

end w439130.v274497
