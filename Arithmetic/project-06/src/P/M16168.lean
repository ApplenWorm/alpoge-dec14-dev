module
public import P.M39842

@[expose] public section

noncomputable section
namespace w439130.V.w121505

namespace w235896

private theorem w604011 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' := by
  unfold size
  exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

private theorem w834251 {X : ℕ} (hX : 2 ≤ X) : 0 ≤ Real.log X :=
  Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))

private theorem w551675 {n N : ℕ} {t : ℝ} (h : n ≤ N) (ht : 0 ≤ t) :
    (n : ℝ) * t ≤ (N : ℝ) * t :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast h) ht

private theorem w121881 {ι : Type} {k k' Q : ℕ} {J : ℝ} {H : MvPolynomial ι ℤ} (hk : k ≤ k')
    (h : w439130.v665907 k Q J H) : w439130.v665907 k' Q J H :=
  ⟨h.1.trans hk, h.2⟩

end w235896

open w235896 in
theorem w865325 : w235896 := by
  intro F _ 𝒢 a X L L' J hD
  obtain ⟨_, _, _, hX, m, hm, hH⟩ := hD
  have w463900 := w834251 hX
  refine ⟨?_, fun a₁ L₁ L₁' hs ha hL hL' ↦ ⟨hs, ha, hL, hX, m, ?_, ?_⟩⟩
  · exact (w551675 (Nat.pow_le_pow_left (by omega) _) w463900).trans hm
  · exact (w551675 (Nat.pow_le_pow_right (by omega) (w604011 hL')) w463900).trans hm
  · exact fun H w713276 w472424 ↦ hH H w713276 (w121881 (w604011 hL') w472424)

end w439130.V.w121505
