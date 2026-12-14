module
public import P.M16056

@[expose] public section

noncomputable section
namespace w387988.w897473
open IntermediateField

namespace w919008
section Kernel
variable {k L : Type} [Field k] [Field L] [Algebra k L]

private def w967019 (D : Derivation k L L) : IntermediateField k L where
  carrier := {a | D a = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    simp [Derivation.leibniz, ha, hb]
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    simp [ha, hb]
  algebraMap_mem' c := by
    simp only [Set.mem_ofPred_eq]
    exact D.map_algebraMap c
  inv_mem' a ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    simp [Derivation.leibniz_inv, ha]

private theorem w090513 (D : Derivation k L L) {S : Set L} (hS : ∀ s ∈ S, D s = 0)
    {u : L}
    (hu : u ∈ adjoin k S) : D u = 0 :=
  (adjoin_le_iff.mpr (fun s hs => hS s hs) : adjoin k S ≤ w967019 D) hu

end Kernel

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : v354052 k K} {M : Type}
  [DecidableEq M]
  (P : v499093 𝓑.D (𝓑.v185394 ⊕ M))

private theorem w391147 {i i' : M} (h : i' ≠ i) {u : P.L}
    (hu : u ∈ P.v121055 (insert (.inr i) (Set.range Sum.inl))) : P.pd (.inr i') u = 0 := by
  refine w090513 (P.pd (.inr i')) ?_ hu
  intro s hs
  simp only [Set.mem_iUnion, Set.mem_range] at hs
  obtain ⟨p, hp, f, rfl⟩ := hs
  have w713276 : (Sum.inr i' : 𝓑.v185394 ⊕ M) ≠ p := by
    rcases hp with rfl | ⟨a, rfl⟩
    · simpa using h
    · simp
  simp only [P.w981607, w713276, ↓reduceIte]

open Classical in
private def v220501 [Fintype M] (r : M → ℕ) (w106531 : M → Finset P.L) (w457383 : Finset K)
    (R : M → Finset P.L) (i : M) :
    Finset P.L :=
  w106531 i ∪ w457383.map ⟨P.x (.inr i), (P.x (.inr i)).injective⟩ ∪
    (Finset.univ.filter fun l => r l < r i).image
      (fun l => P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) ∪ R i

open Classical in
private theorem w607556 [Fintype M] (r : M → ℕ) (w106531 : M → Finset P.L) (w457383 : Finset K)
    (R : M → Finset P.L) (i : M) :
    w106531 i ∪ w457383.map ⟨P.x (.inr i), (P.x (.inr i)).injective⟩ ⊆ v220501 P r w106531 w457383 R i :=
  fun _ hx => Finset.mem_union_left _ (Finset.mem_union_left _ hx)

open Classical in
private theorem w871278 [Fintype M] (r : M → ℕ) (w106531 : M → Finset P.L) (w457383 : Finset K)
    (R : M → Finset P.L)
    {i l : M} (h : r l < r i) : P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t ∈ v220501 P r w106531 w457383 R i := by
  unfold v220501
  refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
  exact Finset.mem_image.mpr ⟨l, by simpa using h, rfl⟩

open Classical in
private theorem w206789 [Fintype M] (r : M → ℕ) (w106531 : M → Finset P.L) (w457383 : Finset K)
    (R : M → Finset P.L)
    {i : M} {u : P.L} (h : u ∈ R i) : u ∈ v220501 P r w106531 w457383 R i :=
  Finset.mem_union_right _ h

open Classical in
private theorem w747779 [Fintype M] (r : M → ℕ) (w106531 : M → Finset P.L) (w457383 : Finset K)
    (R : M → Finset P.L) {i : M} {u : P.L} (hu : u ∈ v220501 P r w106531 w457383 R i) :
    u ∈ w106531 i ∨ (∃ f ∈ w457383, u = P.x (.inr i) f) ∨
      (∃ l, l ≠ i ∧ u = P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) ∨ u ∈ R i := by
  simp only [v220501, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
    Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and] at hu
  rcases hu with ((hu | ⟨f, hf, rfl⟩) | ⟨l, hl, rfl⟩) | hu
  · exact Or.inl hu
  · exact Or.inr (Or.inl ⟨f, hf, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨l, fun h => by subst h; exact lt_irrefl _ hl, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr hu))

open Classical in
private theorem w603290 [Fintype M] (r : M → ℕ) (hr : Function.Injective r)
    (w106531 : M → Finset P.L)
    (w457383 : Finset K) (R : M → Finset P.L)
    (hc : ∀ i, ∀ u ∈ w106531 i, u ∈ P.v121055 (insert (.inr i) (Set.range Sum.inl)) ∧ P.pd (.inr i) u ≠ 0)
    (h₀ : ∀ u ∈ w457383, 𝓑.D u ≠ 0)
    (hR : ∀ i, ∀ u ∈ R i, P.pd (.inr i) u ≠ 0 ∧ ∀ i', r i < r i' → P.pd (.inr i') u = 0) :
    w971137 (P.pd ∘ Sum.inr) (v220501 P r w106531 w457383 R) := by
  refine ⟨r, hr, fun i u hu => ?_⟩
  simp only [Function.comp_apply]
  simp only [v220501, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
    Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and] at hu
  rcases hu with ((hu | ⟨f, hf, rfl⟩) | ⟨l, hl, rfl⟩) | hu
  · refine ⟨(hc i u hu).2, fun i' hi' => w391147 P ?_ (hc i u hu).1⟩
    rintro rfl
    exact lt_irrefl _ hi'
  · refine ⟨?_, fun i' hi' => ?_⟩
    · simp only [P.w981607, ↓reduceIte]
      intro h
      exact h₀ f hf ((P.x (.inr i)).injective (h.trans (map_zero _).symm))
    · have w713276 : (Sum.inr i' : 𝓑.v185394 ⊕ M) ≠ .inr i := by
        rintro ⟨⟩
        exact lt_irrefl _ hi'
      simp only [P.w981607, w713276, ↓reduceIte]
  · have hli : (Sum.inr i : 𝓑.v185394 ⊕ M) ≠ .inr l := by
      rintro ⟨⟩
      exact lt_irrefl _ hl
    refine ⟨?_, fun i' hi' => ?_⟩
    · simp [P.w981607, hli, 𝓑.w308399]
    · have h1 : (Sum.inr i' : 𝓑.v185394 ⊕ M) ≠ .inr i := by
        rintro ⟨⟩
        exact lt_irrefl _ hi'
      have h2 : (Sum.inr i' : 𝓑.v185394 ⊕ M) ≠ .inr l := by
        rintro ⟨⟩
        exact lt_irrefl _ (hl.trans hi')
      simp only [map_sub, P.w981607, h1, h2, ↓reduceIte, sub_zero]
  · exact hR i u hu

section Order
variable {N : Type} [Fintype N]

open Classical in
private def w888535 (A : Set N) (x : N) : ℕ :=
  if x ∈ A then Fintype.equivFin N x else Fintype.card N + Fintype.equivFin N x

open Classical in
private theorem w654613 (A : Set N) : Function.Injective (w888535 A) := by
  intro x y h
  have hx := (Fintype.equivFin N x).isLt
  have hy := (Fintype.equivFin N y).isLt
  apply (Fintype.equivFin N).injective
  apply Fin.ext
  unfold w888535 at h
  split_ifs at h <;> omega

open Classical in
private theorem w819748 (A : Set N) {x y : N} (hx : x ∈ A) (hy : y ∉ A) :
    w888535 A x < w888535 A y := by
  have := (Fintype.equivFin N x).isLt
  simp only [w888535, hx, hy, ↓reduceIte]
  omega

open Classical in
private theorem w374921 (A : Set N) (x : N) : w888535 A x < 2 * Fintype.card N := by
  have := (Fintype.equivFin N x).isLt
  unfold w888535
  split_ifs <;> omega

end Order

end w919008

open Classical w919008 in
theorem w813164 : w919008 := by
  intro w148780 k K _ _ _ _ hK 𝓑 _ M _ _ P j o a₀ a₁ ho ha w106531 w457383 w962642 hc h₀ h₁
  have h₀₁ : ∀ u ∈ w457383 ∪ w962642, 𝓑.D u ≠ 0 := fun u hu => (Finset.mem_union.mp hu).elim (h₀ u) (h₁ u)
  have hgen := (w148780 k K hK 𝓑 M P j).2 o ho a₀ a₁ ha
  let r : M → ℕ := w888535 (insert o (Set.range j))
  have hr : Function.Injective r := w654613 _
  let r' : M → ℕ := fun x => 2 * Fintype.card M - r x
  have w522991 : ∀ x y, r' x < r' y ↔ r y < r x := by
    intro x y
    have hx : r x < 2 * Fintype.card M := w374921 _ x
    have hy : r y < 2 * Fintype.card M := w374921 _ y
    simp only [r']
    omega
  have hr' : Function.Injective r' := by
    intro x y h
    apply hr
    have h1 := (w522991 x y).not.mp (by omega)
    have h2 := (w522991 y x).not.mp (by omega)
    omega
  let R : M → Finset P.L := fun i => if i ∈ insert o (Set.range j) then ∅ else {v455516 P j o a₀ a₁ i}
  refine ⟨v220501 P r w106531 (w457383 ∪ w962642) R, v220501 P r' w106531 (w457383 ∪ w962642) fun _ => ∅, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine w603290 P r hr w106531 _ R hc h₀₁ fun i u hu => ?_
    by_cases hi : i ∈ insert o (Set.range j)
    · simp only [R, hi, ↓reduceIte] at hu
      simp at hu
    simp only [R, hi, ↓reduceIte, Finset.mem_singleton] at hu
    subst hu
    refine ⟨fun h => (hgen i hi).1 ?_, fun i' hi' => ?_⟩
    · rw [w387988.w897473.v739766, h, zero_div]
    · have w185701 : i' ∉ insert o (Set.range j) := fun h =>
        lt_asymm hi' (w819748 _ h hi)
      exact (hgen i hi).2 i' w185701 (by rintro rfl; exact lt_irrefl _ hi')
  · exact w603290 P r' hr' w106531 _ _ hc h₀₁ fun i u hu => by simp at hu
  · exact fun i => Finset.subset_inter (w607556 P r w106531 _ R i) (w607556 P r' w106531 _ _ i)
  · intro i l hli
    rcases lt_or_gt_of_ne (hr.ne hli) with h | h
    · exact Finset.mem_union_left _ (w871278 P r w106531 _ R h)
    · exact Finset.mem_union_right _ (w871278 P r' w106531 _ _ ((w522991 l i).mpr h))
  · intro i hi
    exact w206789 P r w106531 _ R (by simp only [R, hi, ↓reduceIte, Finset.mem_singleton])
  · intro i u hu
    have hcases : u ∈ w106531 i ∨ (∃ f ∈ w457383 ∪ w962642, u = P.x (.inr i) f) ∨
        (∃ l, l ≠ i ∧ u = P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) ∨ u ∈ R i := by
      rcases Finset.mem_union.mp hu with hu | hu
      · exact w747779 P r w106531 _ R hu
      · rcases w747779 P r' w106531 _ _ hu with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · simp at h
    rcases hcases with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · refine Or.inr (Or.inr (Or.inr ?_))
      by_cases hi : i ∈ insert o (Set.range j)
      · simp only [R, hi, ↓reduceIte] at h
        simp at h
      · exact ⟨hi, by simpa only [R, hi, ↓reduceIte, Finset.mem_singleton] using h⟩

end w387988.w897473

