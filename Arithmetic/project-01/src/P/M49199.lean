import P.M80119

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492
open w439130.w966260.v542217 (w007973)
open w439130.V.v748001 (w714333 w130144)
open Fintype (card)

theorem w566033 : w430635 → w876615 → w716879 →
    w559869 → w960165 → w807129 := by
  intro hC hL hO hR w221249 p _ m Γ θ t k c K S σ ν κ η _ _ _ _ _ _ _ _ _ _ ρ Q x v A w 𝔅 I hΓ hk hρ hQ
    w307406 hxv hu w285542 hI hA
  by_cases w256465 : k < t
  · obtain ⟨a', ha', -⟩ := hu.2
    have w307765 := w221249 p m t k K S σ ν ρ Q x w256465 w307406 (IsUnit.of_mul_eq_one _ ha')
    subst w307765
    have h0 : w578634 p m x v (0 : w007973 K (m + 1) (σ ⊕ ν)) = 0 := by simp [w578634]
    rw [h0, MvPolynomial.coeff_zero]
    exact Submodule.zero_mem _
  · have w502904 : t ≤ k := Nat.le_of_not_lt w256465
    have hcard : card (σ ⊕ ν) ≤ k := by omega
    have hk' : m + Γ + card (σ ⊕ ν) ≤ k := by omega
    have hT : (θ + k + 1) * p ^ m ≤ 2 * k * p ^ m := Nat.mul_le_mul_right _ (by omega)
    obtain ⟨g, hg⟩ := hC p m c k ((θ + k + 1) * p ^ m) K S σ ν η ρ x w hcard hρ
      (fun l => (hxv l).1) hu
    refine hR p m Γ θ t k c K S σ ν κ η ρ Q x g v A w 𝔅 I hΓ hk w502904 hρ hQ hxv hg
      (fun I' hI' => hL p m Γ θ c k _ K S σ ν η ρ Q x g w 𝔅 I' hΓ hk hQ (fun l => (hxv l).1) hg
        w285542 hI')
      (fun I' hI' w895881 => hO p m Γ t c k _ K S σ ν η ρ Q x g w I' hΓ hk' hT hρ hQ w307406
        (fun l => (hxv l).1) hu hg hI' w895881) hI hA

end w439130.w078010
