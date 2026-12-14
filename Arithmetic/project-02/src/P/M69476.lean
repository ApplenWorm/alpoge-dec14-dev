import P.M35663

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w742786
open w541206

variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A} {b : Fin k → A} {u : w209440 k d}

theorem w764141 (hF : w443776) {B : Subalgebra ℂ ℂ⸨X⸩} {γ' : ℕ} (i : A ≤ B) (hA : w060579 A γ)
    (hB : w060579 B γ') (hk : 0 < k) (hφ : w371391 k φ.1) (hf : w371391 (k + 1) f.1) (h : Fin k → A) :
    ∀ᶠ T in cofinite, v376252 (Subalgebra.inclusion i φ) (fun a => Subalgebra.inclusion i (h a)) T = v376252 φ h T := by
  obtain ⟨-, ⟨c, hc, -⟩, -, hu⟩ := hF A γ k φ f hA hk hφ hf
  obtain ⟨-, -, -, hu'⟩ := hF B γ' k (Subalgebra.inclusion i φ) (Subalgebra.inclusion i f) hB hk hφ hf
  have hc' : v294300 c (Subalgebra.inclusion i φ) (Subalgebra.inclusion i f) = 0 :=
    Subtype.ext ((w808340 c _ _).trans ((w808340 c φ f).symm.trans (congrArg Subtype.val hc)))
  obtain ⟨hsep, hT⟩ := hu 0 (c, Fin.elim0) hc
  refine hsep.mono fun T hs => ?_
  have h₁ := (hT T).2.2 hs
  have h₂ := ((hu' 0 (c, Fin.elim0) hc').2 T).2.2 hs
  have hr : BijOn (fun w : B →ₐ[ℂ] ℂ => w.comp (Subalgebra.inclusion i)) (w715738 (Subalgebra.inclusion i φ) T)
      (w715738 φ T) := by
    refine ⟨fun _ hw => hw, fun w hw w' hw' e => h₂.injOn hw hw' (DFunLike.congr_fun e f), fun x hx => ?_⟩
    obtain ⟨w, hw, e⟩ := h₂.surjOn (h₁.mapsTo hx)
    exact ⟨w, hw, h₁.injOn hw hx e⟩
  unfold v376252
  congr 1
  ext a a'
  exact finsum_mem_eq_of_bijOn _ hr fun _ _ => rfl

end w439130.w705092.w742786
