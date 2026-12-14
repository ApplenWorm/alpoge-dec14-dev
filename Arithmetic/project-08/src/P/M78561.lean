import P.M00775
import P.M04901

open MvPolynomial Finsupp
noncomputable section
namespace w439130.w846084
open w357961.w560388.w846893

theorem w932055 : w556550 := by
  intro w494155 d n M p _ hp K _ _ _ ι _ _ dep Ξ e₀ T N θ θ' Q hn w943557 hθ hN hQ hω z
  refine w162881.2 fun I hI => ?_
  have w795580 : D p K I Q ∈ w271546 p dep K 1 N := w606670.2 fun a ha =>
    (w606670.1 (w780248 I hQ) a ha).trans (sub_le_self _ (w073840 (fun _ => zero_le_one) I))
  have hind : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ w892680 d n M) →
      D p K I Q ∈ w084218 dep K (w664217 p K fun l => eval ω (Ξ l)) 1 θ := fun ω h => w230301.2 fun a ha => by
    have h1 := w230301.1 (w080979 I (hω ω h)) a ha
    have h2 : v957260 p (w502878 T) a ≤ v957260 p 1 a := w946431 (fun l => by unfold w502878; split_ifs <;> simp) a
    linarith
  have hsub : ev K dep (w600693.w596062 p n K dep Ξ) (D p K I Q) ∈ w271546 p (w158898 d n) K 1 (M * θ) :=
    w606670.2 fun a ha => (w606670.1 (w600693.w288347 hn w943557 w795580) a ha).trans hN
  have h0 := w494155 d n M p hp K θ _ hθ hsub fun ω h => w600693.w314584 hn ω (hind ω h)
  rw [← w600693.w079847 hn z, h0, map_zero]

end w439130.w846084
