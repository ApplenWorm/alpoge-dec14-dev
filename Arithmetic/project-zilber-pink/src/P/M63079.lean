import Mathlib
import P.M07519
set_option autoImplicit false

namespace w810138.F
open MvPolynomial

private theorem w923903 (S : Set ℂ) (hS : S.Countable) :
    ∃ K' : Subfield ℂ, IsAlgClosed K' ∧ (K' : Set ℂ).Countable ∧ S ⊆ K' := by
  let L := Subfield.closure S
  refine ⟨(algebraicClosure L ℂ).toSubfield, ?_, ?_, ?_⟩
  · exact IsAlgClosure.isAlgClosed (R := L) (K := algebraicClosure L ℂ)
  · have hL : Countable L := by
      rw [← Cardinal.mk_le_aleph0_iff]
      exact (Subfield.cardinalMk_closure_le_max S).trans
        (max_le (Cardinal.mk_le_aleph0_iff.mpr hS.to_subtype) le_rfl)
    have hA : Countable {x : ℂ // IsAlgebraic L x} := by
      rw [← Cardinal.mk_le_aleph0_iff]
      exact (Algebraic.cardinalMk_le_max L ℂ).trans
        (max_le (Cardinal.mk_le_aleph0_iff.mpr hL) le_rfl)
    have w181343 : (((algebraicClosure L ℂ).toSubfield : Subfield ℂ) : Set ℂ) = {x | IsAlgebraic L x} := by
      ext x
      exact mem_algebraicClosure_iff
    rw [w181343]
    exact Set.countable_coe_iff.mp hA
  · intro x hx
    exact (algebraicClosure L ℂ).algebraMap_mem ⟨x, Subfield.subset_closure hx⟩

private theorem w694584 {A κ : Type} (θ : A → κ → ℂ) {K₁ K₂ : Set ℂ} (h : K₁ ⊆ K₂) :
    w704162 θ K₁ ⊆ w704162 θ K₂ := by
  rintro f ⟨k, P, hP, hc, rfl⟩
  exact ⟨k, P, hP, fun m => h (hc m), rfl⟩

end w810138.F

theorem w810138.F.w369837 : w810138.F.w966260 → w810138.F.v575289 → w810138.F.v952115 → w810138.F.w738794 → w810138.F.w260135 → w810138.F.w645496 → w810138.F.w881752 := by
  open w810138.F MvPolynomial in
  intro hN1 _ _ w205450 hP2 w169846 A κ _ X θ 𝒯 w060384 sp w632472 ζ hM hS K hKc w930635 V hV p hp w808703 c₀ j hc₀ hind
  rintro ⟨W, hW, hpW, hWV, w163277, w217862⟩
  have w709709 : (K : Set ℂ).Countable := Set.countable_coe_iff.mp hKc
  obtain ⟨K', w193122, w721836, hsub⟩ := w810138.F.w923903
    ((K : Set ℂ) ∪ Set.range (v343061 θ c₀ p ∘ j)) (w709709.union (Set.countable_range _))
  have hKK' : (K : Set ℂ) ⊆ K' := fun x hx => hsub (Or.inl hx)
  obtain ⟨w832062, -⟩ := w205450 A κ X θ 𝒯 hM
  obtain ⟨-, -, -, hmono, -⟩ := hN1 A X (w357546 θ) w832062
  obtain ⟨hgen, hloc⟩ := hP2 A κ X θ 𝒯 hM
  obtain ⟨-, w799057, -⟩ := w169846 A κ X θ 𝒯 w060384 sp w632472 ζ hM hS
  have hQb : w174506 θ w340002 X := (hS.sub X hS.top).2
  obtain ⟨p', w002257, w791558⟩ := hgen W (K' : Set ℂ) hW w721836
  have w969817 : p ∈ v807956 X θ (K' : Set ℂ) p' := w791558 hpW
  have w469561 : p' ∈ X := (w791558 w002257).1
  have w673175 : θ p' c₀ ≠ 0 := by
    intro h0
    have w365541 : (fun τ => eval (θ τ) (MvPolynomial.X c₀ : MvPolynomial κ ℂ)) ∈ w704162 θ (K' : Set ℂ) := by
      refine ⟨1, MvPolynomial.X c₀, isHomogeneous_X ℂ c₀, fun m => ?_, rfl⟩
      classical
      rw [coeff_X]
      split_ifs
      exacts [K'.one_mem, K'.zero_mem]
    apply hc₀
    simpa using w969817.2 _ w365541 (by simpa using h0)
  have w775088 : ∀ i, v343061 θ c₀ p' (j i) = v343061 θ c₀ p (j i) := by
    intro i
    have h := (hWV w002257).2 i
    simp only [v343061] at h ⊢
    rw [h]
    field_simp
  obtain ⟨j', hj'⟩ := ((hloc hQb K' w193122 p' w469561).2 c₀ w673175).2 (dim X (w357546 θ) W) |>.mp
    (hmono W _ w791558)
  have hle : K ≤ K' := fun x hx => hKK' hx
  let _ : Algebra K K' := (Subfield.inclusion hle).toAlgebra
  have : IsScalarTower K K' ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hx : AlgebraicIndependent K (v343061 θ c₀ p' ∘ j) := by
    convert hind using 1
    funext i
    exact w775088 i
  have hrange : Set.range (v343061 θ c₀ p' ∘ j) ⊆ Set.range (algebraMap K' ℂ) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨_, hsub (Or.inr ⟨i, rfl⟩)⟩, (w775088 i).symm⟩
  have hsum := (hx.sumElim_of_tower hrange hj').comp finSumFinEquiv.symm finSumFinEquiv.symm.injective
  have w513829 : AlgebraicIndependent K (v343061 θ c₀ p' ∘ (Sum.elim j' j ∘ finSumFinEquiv.symm)) := by
    convert hsum using 1
    funext i
    simp only [Function.comp_apply]
    generalize finSumFinEquiv.symm i = s
    cases s <;> rfl
  have hdim := ((hloc hQb K w930635 p' w469561).2 c₀ w673175).2 _ |>.mpr ⟨_, w513829⟩
  have hpp' : v807956 X θ K p ⊆ v807956 X θ K p' := by
    rintro τ ⟨w886642, hτ⟩
    exact ⟨w886642, fun f hf w749629 => hτ f hf (w969817.2 f (w810138.F.w694584 θ hKK' hf) w749629)⟩
  have hss : v807956 X θ K p ⊂ v807956 X θ K p' := by
    refine Set.ssubset_iff_subset_ne.mpr ⟨hpp', fun h => ?_⟩
    rw [← h] at hdim
    omega
  have w532732 : v807956 X θ K p' ⊆ V := by
    obtain ⟨T, hT, w833412⟩ := hV
    have w213421 : p' ∈ V := (hWV w002257).1
    rw [w833412] at w213421 ⊢
    rintro τ ⟨w886642, hτ⟩
    exact ⟨w886642, fun f hf => hτ f (hT hf) (w213421.2 f hf)⟩
  have hlt := w808703.2.2 _ (hloc hQb K w930635 p' w469561).1 hss w532732
  have hd := (w799057 K w930635 p hp).2 (v807956 X θ K p) ⟨hp, fun _ _ h => h⟩ subset_rfl
  have hd' := (w799057 K w930635 p' w469561).2 (v807956 X θ K p') ⟨w469561, fun _ _ h => h⟩ subset_rfl
  have hj := w217862 p' w002257
  omega
