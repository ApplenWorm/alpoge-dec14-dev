import P.M64158

set_option autoImplicit false
noncomputable section
namespace v805736.w390190
open Matrix w810138
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem v202846 (l1 : v804937) : v805736.w390190 := by
  intro g 𝔥 G _ a j w D γ 𝔨 le
  obtain ⟨φ, ψ, h1, h2⟩ := D.rat γ
  have mp : ∀ U V : Set (v460876 g ℚ), U ⊆ 𝔥 → (∀ B, B ∈ V ↔ ∃ A : 𝔥, A.1 ∈ U ∧ (φ A).1 = B) →
      (w600514 U).map ψ = w600514 V := fun U V s h => by
    rw [w600514, w600514, Submodule.map_span]; congr 1; ext Y
    constructor
    · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩
      exact ⟨_, (h _).2 ⟨⟨A, s hA⟩, hA, rfl⟩, (h1 ⟨A, s hA⟩).symm⟩
    · rintro ⟨B, hB, rfl⟩
      obtain ⟨A, hA, rfl⟩ := (h B).1 hB
      exact ⟨_, ⟨A, hA, rfl⟩, h1 A⟩
  have mono : ∀ 𝔩 : Lie g, 𝔩 ≤ 𝔥 → w600514 (𝔩 : Set (v460876 g ℚ)) ≤ w600514 𝔥 := fun 𝔩 h =>
    Submodule.span_mono (Set.image_mono h)
  let w395336 : Lie g := ((𝔨.comap 𝔥.incl).map φ.toLieHom).map 𝔥.incl
  have le' : w395336 ≤ 𝔥 := by rintro _ ⟨A, -, rfl⟩; exact A.2
  have m1 := mp 𝔨 w395336 le fun B => ⟨by rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩; exact ⟨A, hA, rfl⟩,
    by rintro ⟨A, hA, rfl⟩; exact ⟨_, ⟨A, hA, rfl⟩, rfl⟩⟩
  have w066881 := mp 𝔥 𝔥 subset_rfl fun B => ⟨fun h => ⟨φ.symm ⟨B, h⟩, (φ.symm ⟨B, h⟩).2, by simp⟩,
    by rintro ⟨A, -, rfl⟩; exact (φ A).2⟩
  have inj : Function.Injective (ψ.restrict (p := w600514 𝔥) (q := w600514 𝔥) fun Y h => w066881.le ⟨Y, h, rfl⟩) :=
    LinearMap.injective_iff_surjective.2 fun Y => by
      obtain ⟨Z, w512847, e⟩ := w066881.ge Y.2
      exact ⟨⟨Z, w512847⟩, Subtype.ext e⟩
  refine ⟨w395336, le', Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨τ, ⟨hτ, Y, hY, c⟩, rfl⟩
    have m : τ ∈ v232593 𝔥 := ⟨hτ, Y, mono _ le hY, c⟩
    exact ⟨((D.mul τ m).2 γ).1.1, ψ Y, m1.le ⟨Y, hY, rfl⟩, h2 τ m Y c⟩
  · rintro τ ⟨hτ, Y, hY, c⟩
    obtain ⟨e1, e2⟩ := D.mul τ ⟨hτ, Y, mono _ le' hY, c⟩
    obtain ⟨m, w694113⟩ := e2 γ⁻¹
    have e : a γ (a γ⁻¹ τ) = τ := by rw [← (w694113 γ).1, mul_inv_cancel, e1]
    obtain ⟨Z, w512847, rfl⟩ := m1.ge hY
    obtain ⟨Z', hZ', c'⟩ := m.2
    have c2 := h2 _ m Z' c'
    rw [e] at c2
    have u := ((l1 g).1 τ hτ).2.2.2.2
    have : (⟨Z', hZ'⟩ : w600514 (𝔥 : Set (v460876 g ℚ))) = ⟨Z, mono _ le w512847⟩ :=
      inj (Subtype.ext (((u _).1 c2).trans ((u _).1 c).symm))
    obtain rfl : Z' = Z := congrArg Subtype.val this
    exact ⟨_, ⟨m.1, Z', w512847, c'⟩, e⟩

end v805736.w390190
