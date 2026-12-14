module

public import P.M33301

@[expose] public section

noncomputable section
namespace w439130.w843312
open Polynomial w387988.w897473

namespace w771734

theorem w684673 {F K' : Type} [Field F] [Field K'] [Algebra F K'] {ι : Type} (w457693 : v354052 F K')
    (e : ι ≃ w457693.v185394) (f : ι → K') (hf : ∀ a, f a = w457693.s (e a)) (hreg : ∀ a, v024771 F w457693.t (f a)) :
    w457693.v374654 := by
  intro a'
  have h := hreg (e.symm a')
  rwa [hf, Equiv.apply_symm_apply] at h

end w771734

open w771734 in
theorem w725657 : w771734 := by
  intro w388331 w781543 w670208 w951566 w667848 w878374 k K _ _ _ _ G t y hK hG
  obtain ⟨𝓑, w136988, w667559⟩ := w670208 k K hK t hG.transcendental
  obtain ⟨Γ₁, Γ', w517565⟩ := w388331 k K G t y 𝓑 hG w136988
  obtain ⟨Γ₂, w986421⟩ := w781543 w667848 w878374 k K G t y 𝓑 hK hG w136988 w667559 Γ'
  classical
  refine ⟨Γ₁ ∪ Γ₂, fun F _ _ z hz K' _ _ t' y' hG' => ?_⟩
  have hz₁ : w451606 z Γ₁ := ⟨fun g hg => hz.1 g (Finset.mem_union_left _ hg), hz.2⟩
  have hz₂ : w451606 z Γ₂ := ⟨fun g hg => hz.1 g (Finset.mem_union_right _ hg), hz.2⟩
  obtain ⟨w, hw, w257393, hwt, hwy, hreg⟩ := w986421 F z hz₂ K' t' y' hG'
  obtain ⟨w457693, e, w383798, hs⟩ := w517565 F z hz₁ K' t' y' hG' w hw w257393 hwt hwy
  have w387345 : w457693.v374654 :=
    w684673 w457693 e (fun a => w.val (𝓑.s a)) hs (fun a => w383798 ▸ hreg a)
  rw [((w951566 F K' w457693).2.2.2.1 w387345), ((w951566 k K 𝓑).2.2.2.1 w667559), Fintype.card_congr e]

end w439130.w843312
