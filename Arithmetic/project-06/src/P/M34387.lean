import P.M55684
import P.M23190

noncomputable section
namespace w439130.v262029.v819083.w964330
open MvPolynomial w439130.V w439130.V.v817492 w439130.V.v817492.w720699

theorem w036127 (hg : w570292) : w727857 := by
  intro F γ σ K _ _ _ _ s r _ _ 𝒮 ρ c e x' w769879 hT w159613 w547309 hB hA hρ S' _ _ t ϑ hreg
  obtain ⟨hW, -, w713276⟩ := hreg
  have hBs : ∀ l : σ ⊕ Fin r, w930919 (algebraMap F S' ∘ c) t ϑ 𝒮.B ≠ 0 := fun l h =>
    w713276 l (by rw [w156643.v724479, h, div_zero])
  have hx' : (fun l => w930919 (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) w769879 (𝒮.A l) /
      w930919 (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) w769879 𝒮.B) = x' := by
    funext l; rw [← hA l, mul_div_cancel_left₀ _ hB]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · have hgen : w930919 (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) w769879 (w149695 𝒮.B 𝒮.A (ρ i)) = 0 := by
      rw [w376422 _ _ _ _ _ _ hB, hx', hρ i, mul_zero]
    have h := hg F γ (Fin s) K S' c _ w769879 𝒮.W _ hT 𝒮.monic w159613 w547309 hgen t ϑ hW
    rw [w376422 _ _ _ _ _ _ (hBs (.inr i))] at h
    exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ (hBs (.inr i)))
  · have hgen : w930919 (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) w769879
        (𝒮.A (.inl (e j)) - 𝒮.B * Polynomial.C (X (.inr j))) = 0 := by
      simp only [w930919, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C] at hA ⊢
      rw [← hA]; simp [w021680]
    have h := hg F γ (Fin s) K S' c _ w769879 𝒮.W _ hT 𝒮.monic w159613 w547309 hgen t ϑ hW
    simp only [w930919, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C] at h
    rw [w156643.v724479, div_eq_iff (hBs (.inl (e j))), w930919, w930919, sub_eq_zero.1 h]
    simp [w021680, mul_comm]
end w439130.v262029.v819083.w964330
