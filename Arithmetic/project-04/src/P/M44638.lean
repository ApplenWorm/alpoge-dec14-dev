module
public import P.M39924
public import P.M62728
import P.M53852
import P.M29589

@[expose] public section

namespace w387988.v622112


open w351061 UpperHalfPlane
open scoped MatrixGroups

private lemma w533975 {F M : Type} [Field F] [Field M] [Algebra F M]
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} {κ : M →+* ℂ} {ζ : M}
    (P : w478571 F M W p κ ζ) :
    w949631 P.τ = κ (algebraMap F M (w420111 W)) := by
  obtain ⟨Λ, hΛ, hτ, -⟩ := P.lattice
  have w870431 : (W.map (κ.comp (algebraMap F M))).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).2 hΔ
  rw [w432647 w793698.2.2.2.1 _ w870431 Λ hΛ P.τ hτ]
  simp [w420111, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]

theorem w253683 {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ) (p : ℕ)
    [Fact p.Prime] (hp : 1000 ≤ p) (τ : ℍ) (j : L) (hj : ι j = w949631 τ) (h0 : j ≠ 0)
    (h1728 : j ≠ 1728) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra L M) (_ : FiniteDimensional L M)
      (_ : IsGalois L M) (κ : M →+* ℂ) (ζ : M) (W : WeierstrassCurve L)
      (P : w478571 L M W p κ ζ) (γ : SL(2, ℤ)),
      κ.comp (algebraMap L M) = ι ∧ IsPrimitiveRoot ζ p ∧ W.Δ ≠ 0 ∧ w420111 W = j ∧ P.τ = γ • τ := by
  have hjm : j - 1728 ≠ 0 := sub_ne_zero.2 h1728
  have hΔ : (WeierstrassCurve.ofJNe0Or1728 j).Δ ≠ 0 := by
    rw [WeierstrassCurve.ofJNe0Or1728_Δ]
    exact mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ hjm)
  have w436931 : w420111 (WeierstrassCurve.ofJNe0Or1728 j) = j := by
    rw [w420111, WeierstrassCurve.ofJNe0Or1728_c₄, WeierstrassCurve.ofJNe0Or1728_Δ]
    field_simp
  obtain ⟨M, w768789, iN, iA, w951392, w882648, κ, ζ, w696482, e, τ', w547309, -, hζ, hκ, -, he, w119982, hcyc, -⟩ :=
    w763992 L _ _ ι p hΔ hΔ hp
  let P : w478571 L M (w696482 0) p κ ζ :=
    { e := e 0
      w792893 := (he 0).1
      w634639 := (he 0).2
      τ := τ' 0
      lattice := w119982 0
      cyclotomic := fun σ A hA => hcyc σ 0 A hA }
  have w647932 : (w696482 0).Δ ≠ 0 := by rw [w547309]; exact hΔ
  have w044308 : w949631 τ = w949631 P.τ := by
    rw [w533975 w647932 P, w547309, w436931, ← RingHom.comp_apply, hκ, hj]
  obtain ⟨γ, hγ⟩ := (w793698.1.2 τ P.τ).1 w044308
  exact ⟨M, w768789, iN, iA, w951392, w882648, κ, ζ, w696482 0, P, γ, hκ, hζ, w647932, by rw [w547309]; exact w436931, hγ.symm⟩

end w387988.v622112
