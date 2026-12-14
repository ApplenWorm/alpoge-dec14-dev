import P.M15216

noncomputable section

open MeasureTheory Set Filter Topology Polynomial
open scoped LaurentSeries ENNReal

namespace w439130.w705092.w303889
open w772194 (v506607)

open w735001 in
theorem w441519 : w415990 := by
  intro L E A γ ψ a ψ' a' D D' ω hA hc hψ hψ' hr hr'
  obtain ⟨k, φ, b, U, x, hφ, hb, H⟩ := w815482 E hA hc
  have hU := H.w023062
  obtain ⟨σ, hσ⟩ : ∃ σ, w975985 U σ := by
    choose! r hr σ hσ using fun z hz => v776857.w334082 (x := z) L.w793227 hU.1 hz
    exact ⟨σ, fun z hz => ⟨_, (hσ z hz).1, Metric.mem_ball_self (hr z hz), (hσ z hz).2⟩⟩
  obtain ⟨P, hP, w167635⟩ := w405918 hb hφ hψ hψ' hr hr'
  rw [H.w853128 L hσ hψ a hr.1, H.w853128 L hσ hψ' a' hr'.1]
  refine v776857.w899902 (((H.w725473 _ (H.w998366 P) (H.exists_ne_zero P hP)).image _).measure_zero _)
    fun z hz => ?_
  obtain ⟨O, hO, w490566, w305231⟩ := hσ z hz.1
  have hpz : (fun _ => U.p z 0) = U.p z := funext fun i => by rw [Subsingleton.elim i 0]
  have w246726 : DifferentiableAt ℂ (fun (s : ℂ) (_ : Fin 1) => s) (U.p z 0) :=
    differentiableAt_pi.2 fun _ => differentiableAt_id
  have hn : O ∈ 𝓝 fun _ => U.p z 0 := hO.1.mem_nhds (hpz ▸ w490566)
  have hd : ∀ y : A, DifferentiableAt ℂ (fun s => x (σ z fun _ => s) y) (U.p z 0) := fun y =>
    DifferentiableAt.comp (g := fun ξ => x (σ z ξ) y) (U.p z 0) (((H.w998366 y).1 O _ hO).differentiableAt hn) w246726
  have key := w167635 (fun s => x (σ z fun _ => s)) (U.p z 0) _ _ ?_ (hd ψ).hasDerivAt (hd ψ').hasDerivAt ?_
  · rw [hpz, w305231] at key
    exact congrArg (‖·‖ₑ ^ 2) key
  · filter_upwards [w246726.continuousAt hn] with s hs
    exact (H.proj _ (hO.2.2 _ hs).1).trans (congrFun (hO.2.2 _ hs).2 0)
  · rw [hpz, w305231]
    exact fun h => hz.2 ⟨hz.1, h⟩

end w439130.w705092.w303889
