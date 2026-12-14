import P.M82316

namespace w439130.w902588.w984841

open Module Polynomial IntermediateField
open scoped NNReal Classical

private theorem w690273 {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (hM : w476863 L t) :
    ∀ s : Finset Ω, (∀ c ∈ s, c ≠ 0) → w181039 fun b : w267866 L t => ∀ c ∈ s, b.1 c = 1 := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; exact ⟨1, one_ne_zero, fun b _ c hc => by simp at hc⟩
  | @insert c s hcs ih =>
    intro h
    have h1 : w181039 fun b : w267866 L t => b.1 c = 1 := ⟨c, h c (Finset.mem_insert_self c s), fun b hb => hb⟩
    have h2 := ih fun d hd => h d (Finset.mem_insert_of_mem hd)
    obtain ⟨a, ha, hab⟩ := hM.both _ _ h1 h2
    refine ⟨a, ha, fun b hb d hd => ?_⟩
    rcases Finset.mem_insert.1 hd with rfl | hd
    · exact (hab b hb).1
    · exact (hab b hb).2 d hd

theorem w504462 : w629154 := by
  intro hA hS L Ω _ _ _ t ht N N'
  have hM := hA.mean L Ω t ht
  have : FiniteDimensional L⟮t⟯ N'.1 := N'.2
  have : Module.Free L⟮t⟯ N'.1 := Module.Free.of_divisionRing _ _
  let e := Module.finBasis L⟮t⟯ N'.1
  let a : Fin (finrank L⟮t⟯ N'.1) → Ω := fun i => (e i : Ω)
  have ha0 : ∀ i, a i ≠ 0 := fun i h => e.ne_zero i (Subtype.ext h)
  have hint : ∀ i, IsIntegral L⟮t⟯ (a i) := fun i => (IsIntegral.of_finite L⟮t⟯ (e i)).algebraMap
  obtain ⟨a0, w008899, hab⟩ := w690273 hM (Finset.univ.biUnion fun i => insert (a i)
      ((((minpoly L⟮t⟯ (a i)).aroots Ω).toFinset.filter (· ≠ a i)).image fun r => a i - r)) (by
    intro c hc
    simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_image, Finset.mem_filter] at hc
    obtain ⟨i, -, rfl | ⟨r, ⟨-, hr⟩, rfl⟩⟩ := hc
    · exact ha0 i
    · exact sub_ne_zero.2 (Ne.symm hr))
  refine ⟨a0, w008899, fun b hb γ hγ => ?_⟩
  have w264725 := hab b hb
  have hfix : ∀ x ∈ N.1, γ x = x := fun x hx => γ.commutes ⟨x, hx⟩
  have hK : ∀ y : L⟮t⟯, γ (y : Ω) = y := fun y => hfix _ (N.1.algebraMap_mem y)
  have hbasis : ∀ i, γ (a i) = a i := by
    intro i
    by_contra w713276
    have w432456 : γ (a i) ∈ (minpoly L⟮t⟯ (a i)).aroots Ω := by
      rw [Polynomial.mem_aroots]
      refine ⟨minpoly.ne_zero (hint i), ?_⟩
      have := Polynomial.aeval_algHom_apply ((γ : Ω →ₐ[N.1] Ω).restrictScalars L⟮t⟯) (a i)
        (minpoly L⟮t⟯ (a i))
      rw [minpoly.aeval, map_zero] at this
      exact this
    have h1 : b.1 (a i - γ (a i)) = 1 := w264725 _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
      Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨γ (a i),
        Finset.mem_filter.2 ⟨Multiset.mem_toFinset.2 w432456, w713276⟩, rfl⟩)⟩)
    have h2 : b.1 (a i) = 1 := w264725 _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_insert_self _ _⟩)
    obtain ⟨c, hc⟩ := hM.residue b (a i) h2.le
    have w982931 : γ (algebraMap L Ω c) = algebraMap L Ω c := hK ⟨_, (L⟮t⟯).algebraMap_mem c⟩
    have h3 : b.1 (γ (a i) - algebraMap L Ω c) < 1 := by
      have : b.1 (γ (a i) - algebraMap L Ω c) = b.1 (a i - algebraMap L Ω c) := by
        rw [hγ (a i - algebraMap L Ω c), map_sub γ, w982931]
      rw [this]
      exact hc
    have h4 : b.1 (a i - γ (a i)) < 1 := by
      have : a i - γ (a i) = (a i - algebraMap L Ω c) - (γ (a i) - algebraMap L Ω c) := by ring
      rw [this]
      exact lt_of_le_of_lt (b.1.map_sub _ _) (max_lt hc h3)
    exact absurd h1 (ne_of_lt h4)
  intro x hx
  suffices H : ∀ y : N'.1, γ (y : Ω) = y from H ⟨x, hx⟩
  intro y
  have hy : y ∈ Submodule.span L⟮t⟯ (Set.range e) := by
    rw [e.span_eq]
    exact Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact hbasis i
  | zero => exact map_zero γ
  | add y z _ _ hy hz =>
    show γ ((y : Ω) + z) = (y : Ω) + z
    rw [map_add, hy, hz]
  | smul c y _ hy =>
    show γ ((c : Ω) * y) = (c : Ω) * y
    rw [map_mul, hy, hK c]

end w439130.w902588.w984841
