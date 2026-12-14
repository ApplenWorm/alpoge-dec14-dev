module
public import P.M55377

@[expose] public section

noncomputable section
namespace w439130.V.w214750.v126221
open MvPolynomial w439130.V.w618655 w439130.V.w618655.Field

namespace w120421

abbrev v929462 : IntermediateField ℚ ℚ := IntermediateField.adjoin ℚ (Set.range fun e : Empty => e.elim)

theorem w029634 (s : Set ℚ) (x : ℚ) : x ∈ IntermediateField.adjoin ℚ s := by
  simpa using (IntermediateField.adjoin ℚ s).algebraMap_mem x

theorem w763599 : IsTranscendenceBasis v929462 (Fin.elim0 : Fin 0 → ℚ) := by
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
  refine ⟨algebraicIndependent_empty_type, ⟨fun x => ?_⟩⟩
  have h := Subalgebra.algebraMap_mem (Algebra.adjoin v929462 (Set.range (Fin.elim0 : Fin 0 → ℚ)))
    (⟨x, w029634 _ x⟩ : v929462)
  exact isAlgebraic_algebraMap (⟨x, h⟩ : Algebra.adjoin v929462 (Set.range (Fin.elim0 : Fin 0 → ℚ)))

theorem w794453 : (⊤ : IntermediateField v929462 ℚ).FG := by
  refine ⟨∅, ?_⟩
  rw [Finset.coe_empty, IntermediateField.adjoin_empty, eq_comm, eq_bot_iff]
  intro x _
  exact (⊥ : IntermediateField v929462 ℚ).algebraMap_mem ⟨x, w029634 _ x⟩

abbrev w381944 : v386368 where
  K := ℚ
  κ := v929462
  w775708 := ⟨∅, by
    show _ = IntermediateField.adjoin ℚ _
    rw [Finset.coe_empty, Set.range_eq_empty, IntermediateField.adjoin_empty]⟩
  fg := w794453
  s := 0
  T := Fin.elim0
  basis := w763599
  D := Fin.elim0
  vertical := fun i => i.elim0
  dual := fun i => i.elim0

abbrev w667821 : w289150 where
  tov386368 := w381944
  γ := Empty
  ι := Empty
  c := fun e => e.elim
  w := fun e => e.elim
  m := 0
  j := Fin.elim0
  z := ⟨⊤, (⊤ : Subring ℚ).subtype⟩
  isLocal := fun f _ _ => Subring.mem_top f⁻¹
  mem := ⟨fun e => e.elim, fun e => e.elim, fun i => i.elim0⟩

theorem w960220 {σ R : Type} [CommRing R] [Algebra R ℚ] [IsEmpty σ] (H : MvPolynomial σ R)
    (t : σ → ℚ) (hR : Function.Injective (algebraMap R ℚ)) (h : aeval t H = 0) : H = 0 := by
  rw [MvPolynomial.eq_C_of_isEmpty H] at h ⊢
  rw [aeval_C] at h
  rw [hR (h.trans (map_zero _).symm), map_zero]

theorem size (g : ℕ) : w667821.v074912 g where
  indep := algebraicIndependent_empty_type
  base := rfl
  top := by
    rw [eq_top_iff]
    intro x _
    exact w029634 _ x
  card_le := by simp
  size := ⟨fun e => e.elim, fun e => e.elim, fun i => i.elim0⟩

theorem w273991 (e : ℕ) (r : ℝ) : ¬ w667821.w069332 e r := by
  rintro (⟨H, hH, -, h⟩ | ⟨H, hH, -, -, h⟩)
  · exact hH (w960220 (σ := Fin 0 ⊕ Fin 0) H _ (algebraMap ℤ ℚ).injective_int h)
  · exact hH (w960220 (σ := Fin 0) H _ (algebraMap ℚ ℚ).injective h)

end w120421

open w120421 in
theorem w827718 : w120421 :=
  ⟨w667821, fun _ g _ w513829 => ⟨size g, ⟨fun e => e.elim, fun i => i.elim0⟩, g, le_rfl, ⟨w513829, fun e => e.elim⟩,
    w273991 _ _⟩⟩

end w439130.V.w214750.v126221
