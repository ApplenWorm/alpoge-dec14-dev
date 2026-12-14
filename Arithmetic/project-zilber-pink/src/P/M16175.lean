module
public import P.M28137
public import Q.M62093
import P.M04901

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893
open MvPolynomial

theorem w551166 (d n M : ℕ) : ∃ B : ℕ, ∀ (p : ℕ) [Fact p.Prime], B < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (N θ : ℝ) (Q : v129527 K fun _ : Fin d => n),
      0 < θ → N ≤ M * θ → Q ∈ w271546 p _ K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) → Q ∈ w084218 _ K (w664217 p K ω) 1 θ) → Q = 0 :=
  w600693.w623496 d n M

theorem w079297 (d n M : ℕ) : ∃ B : ℕ, ∀ (p : ℕ) [Fact p.Prime], B < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Ξ : ι → MvPolynomial (Fin d) ℤ) (e₀ : ℕ) (T : Finset ι) (N θ θ' : ℝ) (Q : v129527 K dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ → Q ∈ w271546 p dep K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) →
        Q ∈ w084218 dep K (w664217 p K fun l => eval ω (Ξ l)) (w502878 T) (θ' + θ)) →
      ∀ z : Fin d → ℤ, Q ∈ w084218 dep K (w664217 p K fun l => eval z (Ξ l)) (w502878 T) θ' := by
  obtain ⟨B, hB⟩ := w600693.w623496 d n M
  refine ⟨B, fun p _ w790301 K _ _ _ ι _ _ dep Ξ e₀ T N θ θ' Q hn w943557 hθ hN hQ hω z =>
    w162881.2 fun I hI => ?_⟩
  have hT : ∀ l, w502878 T l ≤ (1 : ι → ℝ) l := fun l => by unfold w502878; split_ifs <;> norm_num
  have hR : D p K I Q ∈ w271546 p dep K 1 N := w606670.2 fun a ha => by
    have := w606670.1 (w780248 I hQ) a ha
    linarith [w073840 (p := p) (ω := (1 : ι → ℝ)) (fun _ => zero_le_one) I]
  have w974540 : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) →
      D p K I Q ∈ w084218 dep K (w664217 p K fun l => eval ω (Ξ l)) 1 θ := fun ω h => by
    refine w162881.2 fun J w513829 => ?_
    refine w162881.1 (w080979 I (hω ω h)) J ?_
    linarith [w946431 (p := p) hT J]
  have h0 := hB p w790301 K (e₀ * N) θ _ hθ hN (w600693.w288347 hn w943557 hR)
    fun ω h => w600693.w314584 hn ω (w974540 ω h)
  rw [← w600693.w079847 hn z, h0, map_zero]

end w357961.w560388.w846893
