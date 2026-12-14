module
public import P.M49299
public import P.M04861

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial

namespace w473788.w705280

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem w040181 (hρ : v178736 ρ) (ω : w473788 ρ) {L : Type} [Field L] [Algebra k L] {o b : Fin (r + 1)}
    {ξ : Fin (r + 1) → L} (hξ : ω.w402805 o ξ) (hb : ω.Λ b = ∅) (h0 : ξ b ≠ 0) :
    ω.w402805 b fun j => ξ j / ξ b := by
  obtain ⟨P, hP⟩ := v294081.w345183 (ω := ω) hρ hξ.2.2 ⟨o, hξ.1, by rw [hξ.2.1]; exact one_ne_zero⟩
  have hx : (fun j => ξ j / ξ b) = (ξ b)⁻¹ • ξ := funext fun j => by simp [div_eq_inv_mul]
  refine ⟨hb, div_self h0, fun i => ?_⟩
  rw [hx]
  exact v294081.v753664.v754373 hρ (hP.smul (inv_ne_zero h0)) i

theorem w927960 (hρ : v178736 ρ) (ω : w473788 ρ) {L : Type} [Field L] [Algebra k L] {o b : Fin (r + 1)}
    {ξ : Fin (r + 1) → L} (hξ : ω.w402805 o ξ) (hb : ω.Λ b = ∅) (h0 : ξ b ≠ 0) (a : Fin ω.g)
    (D : Derivation k L L) : ω.v080867 a b (fun j => ξ j / ξ b) D = ω.v080867 a o ξ D := by
  rw [w741879 hρ hξ h0 a D]
  simp [w473788.v080867, hb]

end w473788.w705280

open w473788.w705280 in
theorem w473788.w705280 (w190408 : w215539) {k : Type} [Field k] [NumberField k] {r : ℕ}
    {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (hρ : v178736 ρ) (ω : w473788 ρ) (G : ω.w606158)
    (w217862 : ω.v862333) (w005232 : ω.v556251) (K : Type) [Field K] [Algebra k K] (o₁ : Fin (r + 1))
    (ζ : Fin (r + 1) → K) (hgen : ω.v079265 o₁ ζ) (hΛ : ∀ b, ω.Λ b = ∅) {k' : Type} [Field k'] (f : k →+* k')
    {K' : Type} [Field K'] [Algebra k' K'] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K')
    (hξ : (ω.v288993 f).w402805 o ξ) : (ω.v288993 f).w048032 o ξ := by
  intro D hD b l
  by_cases h0 : ξ b = 0
  · simp [h0]
  have w694965 : v178736 fun i => map f (ρ i) := fun i => ⟨_, ((hρ i).choose_spec).map f⟩
  set x : Fin (r + 1) → K' := fun j => ξ j / ξ b
  have hx' : (ω.v288993 f).w402805 b x := w040181 w694965 _ hξ (hΛ b) h0
  obtain ⟨d, hd⟩ := w190408 k r ι ρ hρ ω G w217862 w005232 K o₁ ζ hgen b (hΛ b)
  letI : Algebra k k' := f.toAlgebra
  letI : Algebra k K' := ((algebraMap k' K').comp f).toAlgebra
  haveI : IsScalarTower k k' K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hf : ∀ a, algebraMap k' K' (f a) = algebraMap k K' a := fun _ => rfl
  have hx : ω.w402805 b x := (w473788.w161398 f ω hf b x).1 hx'
  have h := hd K' x hx (D.restrictScalars k) l
  change D (ξ l / ξ b) = _ at h
  rw [h]
  refine Subalgebra.sum_mem _ fun a _ => Subalgebra.mul_mem _ ?_ ?_
  · have w573381 : ω.v080867 a b x (D.restrictScalars k) = (ω.v288993 f).v080867 a o ξ D := by
      rw [← w927960 w694965 _ hξ (hΛ b) h0 a D, w473788.w708622 f ω hf]
      rfl
    obtain ⟨c, hc⟩ := hD a
    rw [w573381, ← hc]
    exact Subalgebra.algebraMap_mem _ c
  · rw [← w086496 f hf, ← MvPolynomial.aeval_range]
    exact ⟨_, rfl⟩

end w387988.w430892
