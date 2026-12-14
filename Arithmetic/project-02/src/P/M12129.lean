import P.M71797

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857
open w772194 (v506607 w142498)

namespace w887204

theorem w057937 (w097175 : w110100) (en : w934778) (el : w216090) {X : Type} [TopologicalSpace X]
    {C : w166840 X 1} (hC : C.w169128) {φ : X → ℝ} (hφ : C.w021741 φ) : C.w580764 φ (C.v838020 φ) := by
  obtain ⟨k, β, e, σ, r, hE⟩ := en X C hC
  obtain ⟨-, -, -, horder, w795580, -⟩ := el X C k β e σ r hC hE
  choose a ha using fun i => horder φ i hφ
  have h := w795580 φ a ((w097175 1 X C hC).2.2.2.2.2.2.2.2 φ hφ).1 ha
  rwa [w377979 hC.1 h]

end w887204

open w887204 in
theorem w319624 : w944173 := by
  intro sh _ w097175 en el X _ C hC
  refine ⟨fun _ _ => w377979 hC.1, w377979 hC.1 (w111882 sh hC), fun f hf h₀ => ?_, fun B hB => ?_,
    fun φ hφ => ?_⟩
  · obtain ⟨ξ, hξ⟩ := w060488 hC.1
    have w474137 : MvPolynomial.eval (fun _ => ξ 0) C.Δ ≠ 0 := by
      rwa [show (fun _ : Fin 1 => ξ 0) = ξ from funext fun i => congrArg ξ (Subsingleton.elim _ _)]
    exact w377979 hC.1 (w371628 sh w097175 hC hf w474137 fun x hx => h₀ x hx.1).1
  · exact w774924 sh w097175 hC hB (w057937 w097175 en el hC (Submodule.subset_span hB))
  · have h := w057937 w097175 en el hC hφ
    refine ⟨h, fun c => w377979 hC.1 (w526528 hC c h), fun ψ hψ => ?_, fun X' _ π d hπ =>
      w377979 (C := C.pull π) hC.1 (w118591 hC h hπ)⟩
    have h' := w057937 w097175 en el hC hψ
    exact ⟨w377979 hC.1 (w722230 hC h h'), fun ⟨_, hc⟩ =>
      w909744 sh hC h h' finite_empty fun _ _ x hx => hc x hx.1⟩

end w439130.w705092.v776857
