import Mathlib
import P.M33870
import P.M20871
import P.M60344
import P.M71685
import P.M67685
import P.M08902
import P.M90985
import P.M48102

namespace v648205.w538264

open NumberField NumberField.InfinitePlace Complex

noncomputable section

theorem w414495 {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (hab : ∀ a b : Gal(L/K), a * b = b * a) (hr : w590000)
    (hhk : w632576) (ψ : Gal(L/K) →* ℂˣ) : w305961 (w636409.w043416 hr ψ) L := by
  classical
  have w313712 : ∀ I : Ideal (𝓞 K), I ≠ ⊥ →
      (w636409.w043416 hr (1 : Gal(L/K) →* ℂˣ)).toFun I = 1 := by
    intro I hI
    induction I using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => exact absurd rfl hI
    | h₂ x hx =>
      rw [Ideal.isUnit_iff.mp hx]
      exact (w636409.w043416 hr (1 : Gal(L/K) →* ℂˣ)).map_top
    | h₃ a p ha hp ih =>
      have hp0 : p ≠ ⊥ := hp.ne_zero
      have hpp : p.IsPrime := (Ideal.prime_iff_isPrime hp0).mp hp
      rw [(w636409.w043416 hr (1 : Gal(L/K) →* ℂˣ)).map_mul, ih ha]
      rw [mul_one]
      exact w636409.w337786 (K := K) (L := L) hr ⟨p, hpp, hp0⟩
  have w372757 : (w636409.w043416 hr (1 : Gal(L/K) →* ℂˣ)).v137734 :=
    fun I hI _ => w313712 I hI
  have hprinc : ∀ χ : Gal(L/K) →* ℂˣ, (w636409.w043416 hr χ).v137734 ↔ χ = 1 := by
    intro χ
    constructor
    · intro h
      by_contra w713276
      exact w636409.w617668 hr hab w713276 h
    · rintro rfl
      exact w372757
  have hmem : ∀ χ : Gal(L/K) →* ℂˣ, χ ∈ w636409.w203552 K L := by
    intro χ
    simp [w636409.w203552]
  choose F w995398 hF using fun χ : Gal(L/K) →* ℂˣ => w434814 hhk (w636409.w043416 hr χ)
  refine ⟨F ψ, fun _ => 1, fun s => ∏ χ ∈ (w636409.w203552 K L).erase ψ, F χ s, w995398 ψ,
    differentiable_const 1, ?_, hF ψ, fun _ _ => one_ne_zero, ?_⟩
  · exact Differentiable.fun_finsetProd (fun χ _ => w995398 χ)
  · intro s hs
    rw [one_mul, Finset.mul_prod_erase (w636409.w203552 K L) (fun χ => F χ s) (hmem ψ),
      Finset.prod_congr rfl (fun χ _ => hF χ s hs), Finset.prod_mul_distrib,
      ← w636409.w249794 hr hab hs]
    congr 1
    rw [Finset.prod_congr rfl (fun χ _ => if_congr (hprinc χ) rfl rfl)]
    rw [Finset.prod_ite_eq' (w636409.w203552 K L) 1 (fun _ => s - 1)]
    simp [hmem 1]

end

end v648205.w538264
