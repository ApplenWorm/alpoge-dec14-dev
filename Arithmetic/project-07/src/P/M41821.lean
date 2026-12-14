module
public import P.M78959

@[expose] public section

noncomputable section
namespace w439130.w979832.w569116
open Polynomial IntermediateField

namespace w073015

theorem w627502 (a : ℚ) : Function.Injective (compRingHom (X + C a) : ℚ[X] →+* ℚ[X]) := by
  intro p q h
  have h' := congrArg (fun r : ℚ[X] => r.comp (X - C a)) h
  simpa [comp_assoc, sub_add_cancel] using h'

theorem w985553 (G : ℚ[X][X]) (a b : ℚ) : (shift G a b).natDegree = G.natDegree := by
  unfold shift
  rw [natDegree_comp, natDegree_X_add_C, mul_one, natDegree_map_eq_of_injective (w627502 a)]

variable {K : Type} [Field K] [Algebra ℚ K]

theorem w666885 {t : K} (ht : Transcendental ℚ t) (a : ℚ) :
    Transcendental ℚ (t - algebraMap ℚ K a) := by
  intro h
  apply ht
  simpa using h.add (isAlgebraic_algebraMap (A := K) a)

theorem w497644 (t : K) (a : ℚ) : ℚ⟮t - algebraMap ℚ K a⟯ = ℚ⟮t⟯ := by
  apply le_antisymm
  · rw [adjoin_simple_le_iff]
    exact sub_mem (mem_adjoin_simple_self ℚ t) (IntermediateField.algebraMap_mem _ a)
  · rw [adjoin_simple_le_iff]
    have := add_mem (mem_adjoin_simple_self ℚ (t - algebraMap ℚ K a)) (IntermediateField.algebraMap_mem ℚ⟮t - algebraMap ℚ K a⟯ a)
    simpa using this

theorem w742434 (t y : K) (a b : ℚ) :
    ℚ⟮t - algebraMap ℚ K a, y - algebraMap ℚ K b⟯ = ℚ⟮t, y⟯ := by
  apply le_antisymm
  · rw [adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨sub_mem (subset_adjoin ℚ {t, y} (Set.mem_insert t {y})) (IntermediateField.algebraMap_mem _ a),
      sub_mem (subset_adjoin ℚ {t, y} (Set.mem_insert_of_mem t rfl)) (IntermediateField.algebraMap_mem _ b)⟩
  · rw [adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
    constructor
    · simpa using add_mem (subset_adjoin ℚ {t - algebraMap ℚ K a, y - algebraMap ℚ K b} (Set.mem_insert _ _))
        (IntermediateField.algebraMap_mem ℚ⟮t - algebraMap ℚ K a, y - algebraMap ℚ K b⟯ a)
    · simpa using add_mem (subset_adjoin ℚ {t - algebraMap ℚ K a, y - algebraMap ℚ K b} (Set.mem_insert_of_mem _ rfl))
        (IntermediateField.algebraMap_mem ℚ⟮t - algebraMap ℚ K a, y - algebraMap ℚ K b⟯ b)

theorem w533776 (G : ℚ[X][X]) (t y : K) (a b : ℚ) :
    (shift G a b).eval₂ (aeval (t - algebraMap ℚ K a) : ℚ[X] →ₐ[ℚ] K).toRingHom (y - algebraMap ℚ K b) =
      G.eval₂ (aeval t : ℚ[X] →ₐ[ℚ] K).toRingHom y := by
  unfold shift
  rw [eval₂_comp, eval₂_map]
  have hy : (X + C (C b) : ℚ[X][X]).eval₂ (aeval (t - algebraMap ℚ K a) : ℚ[X] →ₐ[ℚ] K).toRingHom
      (y - algebraMap ℚ K b) = y := by simp
  have hf : ((aeval (t - algebraMap ℚ K a) : ℚ[X] →ₐ[ℚ] K).toRingHom.comp (compRingHom (X + C a))) =
      (aeval t : ℚ[X] →ₐ[ℚ] K).toRingHom := by
    ext
    · simp
    · simp
  rw [hy, hf]

theorem w407065 {G : ℚ[X][X]} {t y : K} (h : w387988.w897473.w887255 G t y) (a b : ℚ) :
    w387988.w897473.w887255 (shift G a b) (t - algebraMap ℚ K a) (y - algebraMap ℚ K b) where
  transcendental := w666885 h.transcendental a
  adjoin_eq := (w742434 t y a b).trans h.adjoin_eq
  root := (w533776 G t y a b).trans h.root
  natDegree_pos := (w985553 G a b).symm ▸ h.natDegree_pos
  natDegree_eq := by rw [w985553, h.natDegree_eq, w497644]

end w073015

open w073015 in
theorem w625391 : w073015 := by
  rintro G a b g ⟨K, _, _, t, y, hm, hc, hg⟩
  exact ⟨K, _, _, _, _, w407065 hm a b, hc, hg⟩

end w439130.w979832.w569116
