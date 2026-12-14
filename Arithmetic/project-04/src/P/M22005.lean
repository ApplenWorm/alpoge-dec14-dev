import P.M35148

namespace w439130.w733592.w805626

open w439130.V IntermediateField

theorem w894207 {k K : Type} [Field k] [NumberField k] [Field K] [Algebra k K] [CharZero K] {p : ℕ}
    (τ : Fin p → K) (f : Fin (p + 1) → K) (hf : ∀ i, IsAlgebraic (adjoin k (Set.range τ)) (f i))
    (L : IntermediateField ℚ K) (hL : ∀ i, τ i ∈ L) :
    (∀ a : k, IsAlgebraic L (algebraMap k K a)) ∧ ∀ i, IsAlgebraic L (f i) := by
  have hk : ∀ a : k, IsAlgebraic L (algebraMap k K a) := fun a =>
    ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) a).algHom (IsScalarTower.toAlgHom ℚ k K)).tower_top L
  refine ⟨hk, fun i => ?_⟩
  let C := algebraicClosure L K
  let w771072 : IntermediateField k K :=
    { C.toSubfield with algebraMap_mem' := fun a => mem_algebraicClosure_iff.mpr (hk a) }
  have hle : adjoin k (Set.range τ) ≤ w771072 := adjoin_le_iff.mpr <| by
    rintro _ ⟨j, rfl⟩
    exact mem_algebraicClosure_iff.mpr (isAlgebraic_algebraMap (⟨τ j, hL j⟩ : L))
  let _ : Algebra (adjoin k (Set.range τ)) C := RingHom.toAlgebra
    { toFun := fun a => ⟨a, hle a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have : IsScalarTower (adjoin k (Set.range τ)) C K := .of_algebraMap_eq fun _ => rfl
  exact ((hf i).extendScalars (S := C) (algebraMap (adjoin k (Set.range τ)) C).injective).restrictScalars (R := L)

theorem w894557 (w908336 : v893284) {k K : Type} [Field k] [NumberField k] [Field K] [Algebra k K] {p : ℕ}
    (τ : Fin p → K) (f : Fin (p + 1) → K) (hτ : AlgebraicIndependent k τ)
    (hf : ∀ i, IsAlgebraic (IntermediateField.adjoin k (Set.range τ)) (f i)) (w029106 : ∀ i, f i ≠ 0) :
    ∃ P ι h τ₀ f₀, v696127 (k := k) τ f P ι h τ₀ f₀ := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let w601501 := Module.finBasis ℚ k
  let S : Finset K := (Finset.univ.image fun j => algebraMap k K (w601501 j)) ∪ Finset.univ.image τ ∪
    Finset.univ.image f
  let F := adjoin ℚ (S : Set K)
  let x' : Fin (S.card + 1) → K := Fin.cons 1 fun i => (S.equivFin.symm i : K)
  have w422418 : ∀ i, x' i = 1 ∨ x' i ∈ S := Fin.cases (Or.inl rfl) fun i => Or.inr (S.equivFin.symm i).2
  have w045178 : ∀ y ∈ S, y ∈ F := fun y hy => subset_adjoin ℚ _ hy
  have hxF : ∀ i, x' i ∈ F := fun i => (w422418 i).elim (fun h => h ▸ F.one_mem) (w045178 _)
  have w438600 : ∀ i, τ i ∈ S := by simp [S]
  have w296595 : ∀ i, f i ∈ S := by simp [S]
  have w302204 : ∀ j, algebraMap k K (w601501 j) ∈ S := by simp [S]
  let x : Fin (S.card + 1) → F := fun i => ⟨x' i, hxF i⟩
  let τ₀ : Fin p → F := fun i => ⟨τ i, w045178 _ (w438600 i)⟩
  let f₀ : Fin (p + 1) → F := fun i => ⟨f i, w045178 _ (w296595 i)⟩
  have w182318 : ∀ a : k, algebraMap k K a ∈ F := by
    intro a
    rw [← w601501.sum_repr a, map_sum]
    refine F.sum_mem fun j _ => ?_
    rw [map_rat_smul (algebraMap k K)]
    exact F.smul_mem (w045178 _ (w302204 j))
  have hadj : adjoin ℚ (Set.range x) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨z, hz⟩ -
    have w428092 : F ≤ (adjoin ℚ (Set.range x)).map F.val := by
      rw [adjoin_map]
      refine adjoin_le_iff.mpr fun y hy => subset_adjoin _ _ ?_
      exact ⟨x (Fin.succ (S.equivFin ⟨y, hy⟩)), ⟨_, rfl⟩, by simp [x, x']⟩
    obtain ⟨w, hw, hwz⟩ := w428092 hz
    exact (Subtype.ext hwz : w = ⟨z, hz⟩) ▸ hw
  have hE : ∀ b, IsAlgebraic (adjoin ℚ (Set.range τ₀)) (x b) := by
    intro b
    let e := (adjoin ℚ (Set.range τ₀)).equivMap F.val
    have hL : ∀ i, τ i ∈ (adjoin ℚ (Set.range τ₀)).map F.val :=
      fun i => ⟨τ₀ i, subset_adjoin _ _ ⟨i, rfl⟩, rfl⟩
    refine (isAlgebraic_ringHom_iff_of_comp_eq e F.val Subtype.val_injective (by ext; rfl)).mp ?_
    obtain ⟨hk, w741467⟩ := w894207 τ f hf _ hL
    change IsAlgebraic _ (x' b)
    rcases w422418 b with h | h
    · rw [h]; exact isAlgebraic_one
    · simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at h
      rcases h with (⟨j, hj⟩ | ⟨j, hj⟩) | ⟨j, hj⟩ <;> rw [← hj]
      · exact hk _
      · exact isAlgebraic_algebraMap (⟨τ j, hL j⟩ : (adjoin ℚ (Set.range τ₀)).map F.val)
      · exact w741467 j
  have hAlg : Algebra.IsAlgebraic (adjoin ℚ (Set.range τ₀)) F := by
    have htop : (algebraicClosure (adjoin ℚ (Set.range τ₀)) F).restrictScalars ℚ = ⊤ := by
      rw [eq_top_iff, ← hadj, adjoin_le_iff]
      rintro _ ⟨b, rfl⟩
      exact mem_algebraicClosure_iff.mpr (hE b)
    refine ⟨fun y => mem_algebraicClosure_iff.mp ?_⟩
    have hy : y ∈ (algebraicClosure (adjoin ℚ (Set.range τ₀)) F).restrictScalars ℚ := htop ▸ trivial
    exact hy
  have hind : AlgebraicIndependent ℚ τ₀ :=
    AlgebraicIndependent.of_comp F.val (hτ.restrictScalars (algebraMap ℚ k).injective)
  have w404670 : IsTranscendenceBasis ℚ τ₀ :=
    isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr ⟨hind, isAlgebraic_adjoin_iff_top.mp hAlg⟩
  have hT : @IsTranscendenceBasis (Fin p) ℚ F _ _ DivisionRing.toRatAlgebra τ₀ := by convert w404670
  obtain ⟨b, hb⟩ := w739660 w908336 τ₀ hT
  have w713276 : ∀ i, x i ≠ 0 := by
    intro i h
    have h' : x' i = 0 := congrArg Subtype.val h
    rcases w422418 i with h1 | h1
    · exact one_ne_zero (h1 ▸ h')
    · simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at h1
      rcases h1 with (⟨j, hj⟩ | ⟨j, hj⟩) | ⟨j, hj⟩ <;> rw [← hj] at h'
      · exact (w601501.ne_zero j) ((map_eq_zero_iff _ (algebraMap k K).injective).mp h')
      · exact hτ.ne_zero j h'
      · exact w029106 j h'
  let P : w351061.Pair :=
    { K := F
      M := S.card
      x := x
      x_zero := Subtype.ext rfl
      x_ne := w713276
      w501751 := by convert hadj
      n := p
      w107538 := b
      r := 1
      g := fun _ => 1
      deg := fun _ => 0
      homogeneous := fun _ => MvPolynomial.isHomogeneous_one _ _
      proper := ⟨0, by simp⟩ }
  exact ⟨P, F.val.toRingHom, rfl, τ₀, f₀, fun a => ⟨⟨_, w182318 a⟩, rfl⟩, fun i => rfl, fun i => rfl, hT, hb⟩

end w439130.w733592.w805626
