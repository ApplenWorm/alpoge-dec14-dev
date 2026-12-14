module
public import P.M89144

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F L : Type} [Field F] [Field L] [Algebra F L]

def w087859 {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point) {Ω : Type} [Field Ω] [Algebra L Ω]
    (ν : AddValuation Ω (WithTop ℝ)) (κ : w012249 p →+* L) (x : Ω) (g : SL(2, ℤ)) (Λ : ℝ) :
    Prop :=
  ∀ (k : Fin 3) (a : Fin 2 → ZMod p) (β : ℕ → w012249 p), a ≠ 0 →
    w899367 p p (fun τ => w258430 k p *
      w709496 k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec a) τ) (fun i => β i) →
    ∃ D₀ : ℕ, ∀ D, D₀ ≤ D → ((Λ : ℝ) : WithTop ℝ) ≤
      ν (algebraMap L Ω ((w258430 k p : L) * w267276 e k a) * x ^ p -
        ∑ i ∈ Finset.range (D + 1), algebraMap L Ω (κ (β i)) * x ^ i)

theorem w087859.mono {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime]
    {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point} {Ω : Type} [Field Ω] [Algebra L Ω]
    {ν : AddValuation Ω (WithTop ℝ)} {κ : w012249 p →+* L} {x : Ω} {g : SL(2, ℤ)}
    {Λ Λ' : ℝ} (h : w087859 e ν κ x g Λ) (hΛ : Λ' ≤ Λ) : w087859 e ν κ x g Λ' := by
  intro k a β ha hβ
  obtain ⟨D₀, hD⟩ := h k a β ha hβ
  exact ⟨D₀, fun D w341762 => le_trans (WithTop.coe_le_coe.2 hΛ) (hD D w341762)⟩

end w387988
