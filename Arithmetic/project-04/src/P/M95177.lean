import P.M57935

set_option autoImplicit false
noncomputable section
namespace w803620.w254386
open MvPolynomial IntermediateField Set

theorem gen {k ι : Type} [Field k] (Z : Set (ι → k)) (w713276 : Z.Nonempty)
    (hp : ∀ A B : MvPolynomial ι k, (∀ x ∈ Z, eval x (A * B) = 0) → (∀ x ∈ Z, eval x A = 0) ∨ ∀ x ∈ Z, eval x B = 0) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (ξ : ι → L), ∀ P, aeval ξ P = 0 ↔ ∀ x ∈ Z, eval x P = 0 := by
  let I : Ideal (MvPolynomial ι k) :=
    { carrier := {P | ∀ x ∈ Z, eval x P = 0}
      add_mem' := fun {a b} ha hb x hx => by rw [map_add, ha x hx, hb x hx, add_zero]
      zero_mem' := fun x _ => map_zero _
      smul_mem' := fun c a ha x hx => by rw [smul_eq_mul, map_mul, ha x hx, mul_zero] }
  haveI : I.IsPrime := ⟨fun h => by
    obtain ⟨x, hx⟩ := w713276
    have h1 : (1 : MvPolynomial ι k) ∈ I := h ▸ Submodule.mem_top
    have h2 : eval x (1 : MvPolynomial ι k) = 0 := h1 x hx
    rw [map_one] at h2
    exact one_ne_zero h2, fun {a b} h => hp a b h⟩
  refine ⟨I.ResidueField, inferInstance, inferInstance, fun i => algebraMap (MvPolynomial ι k) _ (X i), fun P => ?_⟩
  have e : aeval (fun i => algebraMap (MvPolynomial ι k) I.ResidueField (X i)) =
      IsScalarTower.toAlgHom k (MvPolynomial ι k) I.ResidueField := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [aeval_X]
    rfl
  rw [e]
  exact Ideal.algebraMap_residueField_eq_zero

theorem w361913 {α : Type} (𝒵 : Set (Set α)) (S : Set α) (h : S ⊆ ⋃₀ 𝒵) (hs : ∀ Z ∈ 𝒵, Z.Subsingleton) :
    S.encard ≤ 𝒵.encard := by
  choose! f hf hx using fun x (hx : x ∈ S) => mem_sUnion.1 (h hx)
  refine Set.encard_le_encard_of_injOn (f := f) (fun x h => hf x h) fun x h y h' e => ?_
  exact hs _ (hf x h) (hx x h) (e ▸ hx y h')

theorem w026669 : w803620.w618805 := by
  intro w511153 k _ _ _ N δ d
  obtain ⟨B, hB⟩ := w511153 (fun _ => N) k N δ d
  refine ⟨B, fun t ht K hK X hX hg => ?_⟩
  obtain ⟨𝒵, hc, hu, hz⟩ := hB t ht K hK X hX
  refine (w361913 𝒵 _ hu fun Z w512847 => ?_).trans hc
  obtain ⟨⟨⟨T, hT⟩, w713276, hp⟩, e, -, -, hd⟩ := hz Z w512847
  have w437781 : Z ⊆ X := fun x hx => (hT ▸ hx : x ∈ {x ∈ X | ∀ A ∈ T, eval x A = 0}).1
  obtain ⟨L, _, _, ξ, hξ⟩ := gen Z w713276 hp
  have hb : adjoin k (range ξ) = ⊥ := by
    by_contra hb
    refine hd ⟨L, inferInstance, inferInstance, ξ, MvPolynomial.X, 1, adjoin k (range ξ), hξ, fun i => ?_, ?_, ?_, hb,
      hg L ξ fun P hP => (hξ P).2 fun x hx => hP x (w437781 hx)⟩
    · rw [totalDegree_X]
      exact i.pos
    · rw [totalDegree_one]
      exact Nat.zero_le _
    · simp only [aeval_X, map_one, div_one]
  intro x hx y hy
  funext i
  have hi : ξ i ∈ (⊥ : IntermediateField k L) := hb ▸ subset_adjoin k _ (mem_range_self i)
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 hi
  have h0 := (hξ (MvPolynomial.X i - C c)).1 (by rw [map_sub, aeval_X, aeval_C, hc, sub_self])
  have h1 := h0 x hx
  have h2 := h0 y hy
  rw [map_sub, eval_X, eval_C, sub_eq_zero] at h1 h2
  rw [h1, h2]

end w803620.w254386
