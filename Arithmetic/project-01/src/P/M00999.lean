import P.M14404

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893
open w439130.w966260.v542217 (w007973 w717044)

namespace w520516

private theorem w746071 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {t t' : ℝ} (h : t' ≤ t) :
    w360719 p dep K 1 t ≤ w360719 p dep K 1 t' :=
  restrictSupport_mono K fun _ ha => le_trans h ha

private theorem w460773 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {k k' : ℝ} (h : k ≤ k') :
    w271546 p dep K 1 k ≤ w271546 p dep K 1 k' :=
  restrictSupport_mono K fun _ ha => le_trans ha h

private theorem w965670 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) {ι κ : Type}
    {t t' : ℝ} {k k' : ℕ} (ht : t' ≤ t) (hk : k ≤ k') (r : w300491 p κ (w007973 K n ι)) :
    w717044 p K n t k r ≤ w717044 p K n t' k' r :=
  Submodule.map_mono (inf_le_inf (w746071 ht) (w460773 (by exact_mod_cast hk)))

end w520516

open w520516 in
theorem w267066 : w520516 := by
  intro p _ m K σ ν _ _ _ _ ρ θ θ' k k' Q hθ hk ⟨E, hE, hQ⟩
  exact ⟨E, hE.trans hk, mul_le_mul' (w965670 p K (m + 1) (by exact_mod_cast hθ) hk _)
    (w460773 (by exact_mod_cast hk)) hQ⟩

end w439130.w078010
