module
public import P.M74491
public import P.M11417
public import P.M98546
public import P.M52652

@[expose] public section

noncomputable section

namespace w439130.w250134

open w563048.V w655421 IntermediateField Module Polynomial

namespace v760493

variable {k L : Type} [Field k] [Field L] [Algebra k L] {ι : Type} [Fintype ι] {x : L} {y : ι → L}

theorem w654147 [IsAlgClosed k] [w523590 k L] {w091031 w084172 : Type} [Field w091031] [Field w084172] [Algebra w091031 w084172]
    [IsAlgClosed w091031] [w523590 w091031 w084172] {R : v760493 k L w091031 w084172} (hP : R.v967289 x) {t : L} (ht : R.w595652 t) {n : ℕ}
    {a b : Fin n → L} (ha : ∀ i, a i ∈ w557198 k t) (hb : ∀ i, b i ∈ w557198 k t)
    (w437021 : ∀ i, a i ∈ R.W) (w994756 : ∀ i, b i ∈ R.W) {Q : v921748 w091031 w084172} (hQ : Q.1 (R.v711957 t) ≤ 1) :
    Q.1 (R.v711957 (∑ i, a i * w093574 k x (b i))) ≤ WithZero.exp (w963748 w091031 (R.v711957 x) Q) := by
  rw [w540089 fun i _ => mul_mem (w437021 i) (hP.w024263 _ (w994756 i))]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [w307955 (w437021 i) (hP.w024263 _ (w994756 i)), hP.w935466 _ (w994756 i), map_mul]
  exact mul_le_of_le_one_of_le (ht.w963770 (ha i) Q hQ)
    (w554315 hP.w584032 (ht.w963770 (hb i) Q hQ))

theorem w723279 [IsAlgClosed k] [w523590 k L] (hx : w903725 k x)
    (hy : Submodule.span k⟮x⟯ (Set.range y) = ⊤) :
    ∃ T : Finset k, ∀ (w091031 w084172 : Type) [Field w091031] [Field w084172] [Algebra w091031 w084172] [IsAlgClosed w091031] [w523590 w091031 w084172]
      (R : v760493 k L w091031 w084172), R.w012146 x y → (∀ a ∈ T, a ∈ R.w946951) → R.v967289 x →
        w236986 k L = w236986 w091031 w084172 := by
  classical
  let e := Module.finBasis k (w169090 (w963748 k x))
  let u : Fin (finrank k (w169090 (w963748 k x))) → L := fun i => (e i : L)
  have hu : LinearIndependent k u := e.linearIndependent.map' _ (w169090 (w963748 k x)).ker_subtype
  have hmem : ∀ i, u i ∈ w169090 (w963748 k x) := fun i => (e i).2
  have hxi : Transcendental k x⁻¹ := fun h => hx.1 (IsAlgebraic.inv_iff.1 h)
  choose n a b ha hb hab using fun i => w411938 hx hx.1 (hmem i)
  choose n' a' b' ha' hb' hab' using fun i => w411938 hx hxi (hmem i)
  obtain ⟨T₁, hT₁⟩ := w895032 hy hu
  let s : Finset L := Finset.univ.biUnion fun i =>
    (Finset.univ.image (a i) ∪ Finset.univ.image (b i)) ∪ (Finset.univ.image (a' i) ∪ Finset.univ.image (b' i))
  obtain ⟨T₂, hT₂⟩ := w099520 hy s
  refine ⟨T₁ ∪ T₂, fun w091031 w084172 _ _ _ _ _ R hF hT hP => le_antisymm ?_ hF.w712338.w554033⟩
  have hO := hT₁ w091031 w084172 R hF fun c hc => hT c (Finset.mem_union_left _ hc)
  have hW := hT₂ w091031 w084172 R hF fun c hc => hT c (Finset.mem_union_right _ hc)
  have w939158 : ∀ i, ∀ {f : L}, f ∈ (Finset.univ.image (a i) ∪ Finset.univ.image (b i)) ∪
      (Finset.univ.image (a' i) ∪ Finset.univ.image (b' i)) → f ∈ s :=
    fun i _ hf => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hf⟩
  have w588651 : ∀ {m : ℕ} {g : Fin m → L} (j : Fin m), g j ∈ Finset.univ.image g :=
    fun j => Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have hs : ∀ i, (∀ j, a i j ∈ R.W) ∧ (∀ j, b i j ∈ R.W) ∧ (∀ j, a' i j ∈ R.W) ∧ (∀ j, b' i j ∈ R.W) :=
    fun i => ⟨fun j => hW _ (w939158 i (Finset.mem_union_left _ (Finset.mem_union_left _ (w588651 j)))),
      fun j => hW _ (w939158 i (Finset.mem_union_left _ (Finset.mem_union_right _ (w588651 j)))),
      fun j => hW _ (w939158 i (Finset.mem_union_right _ (Finset.mem_union_left _ (w588651 j)))),
      fun j => hW _ (w939158 i (Finset.mem_union_right _ (Finset.mem_union_right _ (w588651 j))))⟩
  have hres : ∀ i, R.v711957 (u i) ∈ w169090 (w963748 w091031 (R.v711957 x)) := by
    intro i Q
    by_cases hQ : Q.1 (R.v711957 x) ≤ 1
    · rw [hab i]
      exact w654147 hP hF.w712338 (ha i) (hb i) (hs i).1 (hs i).2.1 hQ
    · have hQ' : Q.1 (R.v711957 x⁻¹) ≤ 1 := by
        rw [w842133, map_inv₀]
        exact inv_le_one_of_one_le₀ (le_of_lt (not_le.1 hQ))
      rw [hab' i]
      exact w654147 hP hF.w712338.v308409 (ha' i) (hb' i) (hs i).2.2.1 (hs i).2.2.2 hQ'
  have hli : LinearIndependent w091031 fun i => (⟨R.v711957 (u i), hres i⟩ : w169090 (w963748 w091031 (R.v711957 x))) :=
    LinearIndependent.of_comp (w169090 (w963748 w091031 (R.v711957 x))).subtype hO.linearIndependent
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  have h1 := (w408814 hx).2
  have h2 := (w408814 hP.w584032).2
  unfold v750528 at h1 h2
  omega

end v760493

end w439130.w250134
