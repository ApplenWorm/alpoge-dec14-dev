import P.M49963
import P.M76739

noncomputable section

namespace w439130.w893729.w657597

open Module w902588 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace w447010

def G {Ω Y Y' ι : Type} [Field Ω] [AddCommGroup Y] [Module Ω Y] [AddCommGroup Y'] [Module Ω Y']
    (U : Submodule Ω Y) (p : ι → Y →ₗ[Ω] Y') (S : Set ι) : Submodule Ω Y :=
  U ⊓ ⨅ j ∈ S, LinearMap.ker (p j)

section
variable {Ω Y Y' ι : Type} [Field Ω] [AddCommGroup Y] [Module Ω Y] [AddCommGroup Y']
  [Module Ω Y'] {U : Submodule Ω Y} {p : ι → Y →ₗ[Ω] Y'}

theorem w306240 {S : Set ι} {φ : Y} : φ ∈ G U p S ↔ φ ∈ U ∧ ∀ j ∈ S, p j φ = 0 := by
  simp [G, Submodule.mem_iInf]

theorem w614019 : G U p ∅ = U := by
  ext φ; simp [w306240]

theorem w999445 (h : ∀ φ ∈ U, (∀ i, p i φ = 0) → φ = 0) : G U p Set.univ = ⊥ := by
  ext φ
  simp only [w306240, Set.mem_univ, true_implies, Submodule.mem_bot]
  exact ⟨fun h' => h φ h'.1 h'.2, fun h' => by subst h'; simp⟩

theorem w549316 [LinearOrder ι] (i : ι) :
    G U p {j | i < j} ⊓ LinearMap.ker (p i) = G U p {j | i ≤ j} := by
  ext φ
  simp only [Submodule.mem_inf, w306240, Set.mem_setOf_eq, LinearMap.mem_ker]
  constructor
  · rintro ⟨⟨hU, h⟩, hi⟩
    exact ⟨hU, fun j hj => (lt_or_eq_of_le hj).elim (h j) fun e => e ▸ hi⟩
  · rintro ⟨hU, h⟩
    exact ⟨⟨hU, fun j hj => h j hj.le⟩, h i le_rfl⟩

theorem w098538 (W : Submodule Ω Y) [FiniteDimensional Ω W] (f : Y →ₗ[Ω] Y') :
    finrank Ω (W.map f) + finrank Ω (W ⊓ LinearMap.ker f : Submodule Ω Y) = finrank Ω W := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict W)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  rw [← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
  exact h

end

theorem telescope {ι M : Type} [Fintype ι] [LinearOrder ι] [AddCommGroup M] (f : Set ι → M) :
    ∑ i, (f {j | i < j} - f {j | i ≤ j}) = f ∅ - f Set.univ := by
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card ι = n := ⟨_, rfl⟩
  let e : Fin n ≃o ι := Fintype.orderIsoFinOfCardEq ι hn
  let g : ℕ → M := fun k => f {j | k ≤ ((e.symm j : Fin n) : ℕ)}
  have h1 : ∀ i,
      {j | i < j} = {j | ((e.symm i : Fin n) : ℕ) + 1 ≤ ((e.symm j : Fin n) : ℕ)} := by
    intro i; ext j
    simp only [Set.mem_setOf_eq, Nat.add_one_le_iff, ← Fin.lt_iff_val_lt_val, e.symm.lt_iff_lt]
  have h2 : ∀ i,
      {j | i ≤ j} = {j | ((e.symm i : Fin n) : ℕ) ≤ ((e.symm j : Fin n) : ℕ)} := by
    intro i; ext j
    simp only [Set.mem_setOf_eq, ← Fin.le_iff_val_le_val, e.symm.le_iff_le]
  have h3 : {j : ι | n ≤ ((e.symm j : Fin n) : ℕ)} = ∅ := by
    ext j
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact (e.symm j).isLt
  have h4 : {j : ι | 0 ≤ ((e.symm j : Fin n) : ℕ)} = Set.univ := by
    ext j; simp
  calc ∑ i, (f {j | i < j} - f {j | i ≤ j})
      = ∑ i, (g (((e.symm i : Fin n) : ℕ) + 1) - g ((e.symm i : Fin n) : ℕ)) :=
        Finset.sum_congr rfl fun i _ => by rw [h1, h2]
    _ = ∑ k : Fin n, (g ((k : ℕ) + 1) - g k) :=
        Fintype.sum_equiv e.symm.toEquiv _ _ fun _ => rfl
    _ = ∑ k ∈ Finset.range n, (g (k + 1) - g k) :=
        Fin.sum_univ_eq_sum_range (fun k => g (k + 1) - g k) n
    _ = g n - g 0 := Finset.sum_range_sub g n
    _ = f ∅ - f Set.univ := by simp only [g, h3, h4]

theorem w390442 {L Ω Y : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup Y]
    [Module Ω Y] (hI : w831784 (v463997 (L := L) (t := t))) (ν : w267866 L t → Y → ℝ≥0) :
    w180682 ν (⊥ : Submodule Ω Y) = 0 := by
  have : IsEmpty (Fin (finrank Ω (⊥ : Submodule Ω Y))) := by rw [finrank_bot]; infer_instance
  have h : ∀ b : w267866 L t, w553964 (w907786 Ω (ν b) (v929462 (⊥ : Submodule Ω Y))) = 0 := by
    intro b
    simp [w907786, Finset.univ_eq_empty, w094607]
  show v463997 (fun b => w553964 (w907786 Ω (ν b) (v929462 (⊥ : Submodule Ω Y)))) = 0
  simp_rw [h]
  exact hI.v665726

theorem v460242 {L Ω Y : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup Y]
    [Module Ω Y] {ν : w267866 L t → Y → ℝ≥0} {W : Submodule Ω Y} (h : w092911 ν W) :
    FiniteDimensional Ω W := by
  obtain ⟨-, N, r, e, hs, -⟩ := h
  rw [← hs]
  exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)

end w447010

theorem w447010 : w204326 := by
  intro hB L Ω _ _ _ t ht Y Y' ι _ _ _ _ _ _ ν U p hU hinj
  have hD := hB.2.degree L Ω t ht Y Y' Y'
  have hI := (hB.2.mean L Ω t ht).w327158
  let F : ι → Submodule Ω Y := fun i => w447010.G U p {j | i < j}
  have hF : ∀ i, w092911 ν (F i) := fun i => hD.sub ν U _ hU inf_le_left
  have w995398 : ∀ i, FiniteDimensional Ω (F i) := fun i => w447010.v460242 (hF i)
  have w563258 : FiniteDimensional Ω U := w447010.v460242 hU
  refine ⟨fun i b => v687809 (ν b) (p i) (F i), fun i => (F i).map (p i), ?_, ?_,
    fun i => ⟨(hD.w720259 ν (p i) (F i) (hF i)).1, ?_, ?_⟩⟩
  · have key : ∀ i, (finrank Ω ((F i).map (p i)) : ℤ) =
        (finrank Ω (w447010.G U p {j | i < j}) : ℤ) -
          finrank Ω (w447010.G U p {j | i ≤ j}) := by
      intro i
      have := w447010.w098538 (F i) (p i)
      rw [w447010.w549316] at this
      change (finrank Ω ((F i).map (p i)) : ℤ) = (finrank Ω (F i) : ℤ) - _
      omega
    have hs : ∑ i, ((finrank Ω (w447010.G U p {j | i < j}) : ℤ) -
        finrank Ω (w447010.G U p {j | i ≤ j})) =
        (finrank Ω (w447010.G U p ∅) : ℤ) - finrank Ω (w447010.G U p Set.univ) :=
      w447010.telescope (fun S => (finrank Ω (w447010.G U p S) : ℤ))
    rw [w447010.w614019, w447010.w999445 hinj, finrank_bot, Nat.cast_zero, sub_zero,
      ← Finset.sum_congr rfl fun i _ => key i] at hs
    exact_mod_cast hs.symm
  · have key : ∀ i, w180682 (fun b => v687809 (ν b) (p i) (F i)) ((F i).map (p i)) =
        w180682 ν (w447010.G U p {j | i < j}) - w180682 ν (w447010.G U p {j | i ≤ j}) := by
      intro i
      rw [(hD.w720259 ν (p i) (F i) (hF i)).2, w447010.w549316]
    have hs := w447010.telescope (fun S => w180682 ν (w447010.G U p S))
    simp only [← key, w447010.w614019, w447010.w999445 hinj, w447010.w390442 hI, sub_zero] at hs
    exact hs.symm
  · intro φ hφ w573381
    have w195420 : φ ∈ F i := w447010.w306240.mpr ⟨hφ, w573381⟩
    exact ⟨Submodule.mem_map_of_mem w195420, fun b => w287042 (p i) w195420⟩
  · intro b a ha
    obtain ⟨v, w573381, hva, heq⟩ :=
      ((hB.2.norm Ω Y Y' b.1).w799526 (ν b) (p i) (F i) ((hF i).1 b)).2 a ha
    obtain ⟨hvU, w961853⟩ := w447010.w306240.mp w573381
    exact ⟨v, hvU, w961853, hva, heq⟩

end w439130.w893729.w657597
