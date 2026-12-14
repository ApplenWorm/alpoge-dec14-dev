import P.M91223

noncomputable section
namespace w439130.V.w121505.w416015.w139989
open MvPolynomial

private lemma w124476 {R S γ : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : γ → R)
    (P : MvPolynomial γ ℤ) : f (aeval x P) = aeval (f ∘ x) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem w245593 : w928414 := by
  intro F _ 𝒢 γ c P hc
  let c' : γ → 𝒢.z.A := fun k => ⟨c k, hc k⟩
  have hsub : (aeval c' P : 𝒢.K) = aeval c P := by
    exact w124476 𝒢.z.A.subtype c' P
  have hmem : aeval c P ∈ 𝒢.z.A := hsub ▸ (aeval c' P).2
  refine ⟨hmem, ?_, fun K' _ j => w124476 j c P⟩
  have w107972 : ∀ y (h : y ∈ 𝒢.z.A), 𝒢.z.val y = 𝒢.z.φ ⟨y, h⟩ := fun y h => by
    simp [w439130.V.v294081.val, h]
  have hcomp : 𝒢.z.val ∘ c = 𝒢.z.φ ∘ c' := funext fun k => w107972 (c k) (hc k)
  rw [hcomp, w107972 _ hmem, ← w124476 𝒢.z.φ c' P]
  congr 1
  exact Subtype.ext hsub.symm

end w439130.V.w121505.w416015.w139989
