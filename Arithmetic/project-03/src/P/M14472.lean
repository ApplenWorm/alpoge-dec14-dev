module
public import P.M74835

@[expose] public section

noncomputable section

open w563048.V IntermediateField
open scoped WithZero

namespace w655421

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [w523590 k F]

private theorem w690979 {W D : w385141 k F} (hW : v410370 W) (P : v921748 k F)
    (hD : (W - D + v749107 P).degree < 0) : v750528 (D - v749107 P) + 1 = v750528 D := by
  have w167635 : (v749107 P).degree = 1 := by simp
  have e1 : v750528 (W - D) = 0 := by
    rw [v750528, w947708 ?_, finrank_bot]
    rw [map_add, w167635] at hD
    omega
  have e2 : v750528 (W - (D - v749107 P)) = 0 := by
    rw [v750528, w947708 ?_, finrank_bot]
    rwa [sub_sub_eq_add_sub, add_sub_right_comm]
  have h1 := hW D
  have h2 := hW (D - v749107 P)
  rw [e1] at h1
  rw [e2, map_sub, w167635] at h2
  omega

omit [IsAlgClosed k] [w523590 k F] in
private theorem w036217 {D : w385141 k F} {P : v921748 k F} {f : F} (hf : f ∈ w169090 D)
    (hP : f ∉ w169090 (D - v749107 P)) : P.v121985 f = -D P := by
  have w085608 : f ≠ 0 := by
    rintro rfl
    exact hP (zero_mem _)
  rw [w904456 w085608] at hf
  by_contra w713276
  refine hP ((w904456 w085608).2 fun Q => ?_)
  by_cases hQ : Q = P
  · subst hQ
    have := hf Q
    simp
    omega
  · simpa [Finsupp.single_apply, Ne.symm hQ] using hf Q

private theorem w660658 {D : w385141 k F} {P : v921748 k F} {f : F} (w085608 : f ≠ 0)
    (h : f ∈ w169090 (D - v749107 P)) : P ∈ (w269440 k f + D).support := by
  rw [Finsupp.mem_support_iff, Finsupp.add_apply, w042603]
  have := (w904456 w085608).1 h P
  simp at this
  omega

theorem w089137 {x : F} (hx : w903725 k x) {n : ℕ} (hn : 2 ≤ n)
    (hg : 2 ≤ w236986 k F) :
    ∃ s ∈ w943667 k x n, ∃ s' ∈ w943667 k x n, s ≠ 0 ∧ s' ≠ 0 ∧
      ∀ P : v921748 k F, P.v121985 s = -((n : ℤ) • w963748 k x) P ∨ P.v121985 s' = -((n : ℤ) • w963748 k x) P := by
  have hW := w301084 hx
  obtain ⟨w795580, -⟩ := hW.v957260
  set W := w963748 k x
  set D : w385141 k F := (n : ℤ) • W with hD
  have hneg (P : v921748 k F) : (W - D + v749107 P).degree < 0 := by
    have e : (W - D + v749107 P).degree = (1 - (n : ℤ)) * W.degree + 1 := by
      simp [D, map_sub]
      ring
    rw [e, w795580]
    have h1 : (2 : ℤ) ≤ n := by exact_mod_cast hn
    have h2 : (2 : ℤ) ≤ w236986 k F := by exact_mod_cast hg
    nlinarith
  have w031074 (P : v921748 k F) : ¬ w169090 D ≤ w169090 (D - v749107 P) := fun h => by
    have a := Submodule.finrank_mono h
    have b := w690979 hW P (hneg P)
    unfold v750528 at b
    omega
  obtain ⟨P₀⟩ := (inferInstance : Nonempty (v921748 k F))
  have hbot : w169090 D ≠ ⊥ := fun h => w031074 P₀ (h ▸ bot_le)
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  let p : Option (w269440 k s + D).support → Submodule k (w169090 D) := fun i =>
    i.elim ⊥ fun P => (w169090 (D - v749107 P.1)).comap (w169090 D).subtype
  have hcov : ⋃ i, (p i : Set (w169090 D)) ≠ Set.univ := fun h => by
    obtain ⟨i, hi⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ h
    rcases i with _ | P
    · have : (⟨s, hs⟩ : w169090 D) ∈ (⊥ : Submodule k (w169090 D)) := by
        simp only [p, Option.elim] at hi
        rw [hi]
        trivial
      exact hs0 (by simpa using this)
    · exact w031074 P.1 (Submodule.comap_subtype_eq_top.1 hi)
  obtain ⟨v, w573381⟩ := (Set.ne_univ_iff_exists_notMem _).1 hcov
  simp only [Set.mem_iUnion, not_exists, SetLike.mem_coe] at w573381
  have w961853 : (v : F) ≠ 0 := fun h => w573381 none (by simp [p, Subtype.ext_iff, h])
  refine ⟨s, hs, v, v.2, hs0, w961853, fun P => ?_⟩
  by_cases h : s ∈ w169090 (D - v749107 P)
  · right
    refine w036217 v.2 fun hv' => w573381 (some ⟨P, w660658 hs0 h⟩) ?_
    simpa [p] using hv'
  · exact Or.inl (w036217 hs h)

theorem w429441 {x : F} (hx : w903725 k x) {n m : ℕ} (hn : 2 ≤ n) (hm : n + 2 ≤ m)
    (hg : 2 ≤ w236986 k F) :
    Submodule.span k (Set.image2 (· * ·) (w943667 k x n : Set F) (w943667 k x m)) = w943667 k x (n + m) := by
  obtain ⟨s, hs, s', hs', hs0, w936455, w559697⟩ := w089137 hx hn hg
  have hW := w301084 hx
  obtain ⟨w795580, -⟩ := hW.v957260
  set W := w963748 k x
  have hsum : (m : ℤ) • W + (n : ℤ) • W = ((n + m : ℕ) : ℤ) • W := by
    push_cast
    rw [← add_smul, add_comm (m : ℤ)]
  have w307406 : v750528 (W - (m : ℤ) • W + (n : ℤ) • W) = 0 := by
    rw [v750528, w947708 ?_, finrank_bot]
    have e : (W - (m : ℤ) • W + (n : ℤ) • W).degree = (1 - (m : ℤ) + n) * W.degree := by
      simp [map_sub]
      ring
    rw [e, w795580]
    have h1 : (n : ℤ) + 2 ≤ m := by exact_mod_cast hm
    have h2 : (2 : ℤ) ≤ w236986 k F := by exact_mod_cast hg
    nlinarith
  have key := w309956 (D := (m : ℤ) • W) (D' := (n : ℤ) • W) hW hs hs' hs0 w936455 w559697 w307406
  rw [hsum] at key
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have := w491780 ha hb
    rwa [add_comm, hsum] at this
  · change w169090 _ ≤ _
    rw [key]
    refine sup_le ?_ ?_
    · rintro _ ⟨b, hb, rfl⟩
      exact Submodule.subset_span ⟨s, hs, b, hb, rfl⟩
    · rintro _ ⟨b, hb, rfl⟩
      exact Submodule.subset_span ⟨s', hs', b, hb, rfl⟩

end w655421
