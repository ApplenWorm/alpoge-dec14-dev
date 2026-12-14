import P.M39105
import P.M09545

noncomputable section
namespace w403962.w578840
open w439130 w439130.w845435
open NumberField Polynomial IntermediateField Module WithZero w439130.D

variable {Ω : Type} [Field Ω] [Algebra w340002 Ω]

private theorem w291991 (C : w569116 Ω) : w563048.V.w523590 w340002 Ω := ⟨⟨C.t, C.transcendental, C.finite⟩⟩

private theorem w102670 (C : w569116 Ω) (b : w340002) : w340002⟮C.t - algebraMap w340002 Ω b⟯ = w340002⟮C.t⟯ := by
  apply le_antisymm <;> rw [adjoin_simple_le_iff]
  · exact sub_mem (mem_adjoin_simple_self w340002 C.t) (IntermediateField.algebraMap_mem _ b)
  · simpa using add_mem (mem_adjoin_simple_self w340002 (C.t - algebraMap w340002 Ω b))
      (IntermediateField.algebraMap_mem w340002⟮C.t - algebraMap w340002 Ω b⟯ b)

private theorem w666885 (C : w569116 Ω) (b : w340002) :
    Transcendental w340002 (C.t - algebraMap w340002 Ω b) := by
  have := w291991 C
  rw [w563048.V.w148549]
  rintro ⟨a, h⟩
  exact (w563048.V.w148549.1 C.transcendental) ⟨a + b, by rw [map_add, h, sub_add_cancel]⟩

private theorem w737988 (C : w569116 Ω) (b : w340002) :
    (w563048.V.w269440 w340002 (C.t - algebraMap w340002 Ω b))⁺.degree = C.v838020 := by
  have := w291991 C
  rw [w563048.V.w978816 (w666885 C b)]
  exact_mod_cast congrArg (fun L : IntermediateField w340002 Ω => finrank L Ω) (w102670 C b)

private theorem w954444 (C : w569116 Ω) {v : w563048.V.v921748 w340002 Ω} {b : w340002} {e : ℕ} (h : C.Over v b e) :
    (w563048.V.w269440 w340002 (C.t - algebraMap w340002 Ω b))⁺ v = e := by
  have := w291991 C
  change (w563048.V.w269440 w340002 (C.t - algebraMap w340002 Ω b) v)⁺ = e
  rw [w563048.V.w042603, w563048.V.w345134 h.2, neg_neg, posPart_eq_self.2 (Int.natCast_nonneg e)]

private theorem w692868 {X : Type} {D : X →₀ ℤ} (hD : 0 ≤ D) (S : Finset X) :
    ∑ x ∈ S, D x ≤ D.degree := by
  rw [← Finset.sum_filter_ne_zero, Finsupp.degree]
  exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun x hx => Finsupp.mem_support_iff.2 (Finset.mem_filter.1 hx).2)
    fun x _ _ => hD x

theorem w654141 : w993289 := by
  intro Ω _ _ C
  have := w291991 C
  change (∀ v : w563048.V.v921748 w340002 Ω, v.1 C.t ≤ 1 → ∃ b e, C.Over v b e) ∧
    (∀ (v : w563048.V.v921748 w340002 Ω) b e, C.Over v b e → e ≤ C.v838020) ∧
    (∀ b, {v : w563048.V.v921748 w340002 Ω | ∃ e, C.Over v b e}.encard ≤ C.v838020) ∧
    ∀ w : Ω, (∀ v : w563048.V.v921748 w340002 Ω, v.1 C.t ≤ 1 → v.1 w ≤ 1) → IsIntegral (Algebra.adjoin w340002 {C.t}) w
  refine ⟨fun P w573381 => ?_, fun v b e h => ?_, fun b => ?_, fun w hw => ?_⟩
  · have hb := P.w350113 (f := C.t) w573381
    have h0 : C.t - algebraMap w340002 Ω (P.ev C.t) ≠ 0 := fun e =>
      w666885 C (P.ev C.t) (e ▸ isAlgebraic_zero)
    have hpos := (P.v456744 h0).2 hb
    refine ⟨P.ev C.t, (P.v121985 (C.t - algebraMap w340002 Ω (P.ev C.t))).toNat, by omega, ?_⟩
    rw [P.w719894 h0, Int.toNat_of_nonneg hpos.le]
  · have hle := w692868 (posPart_nonneg (w563048.V.w269440 w340002 (C.t - algebraMap w340002 Ω b))) {v}
    rw [Finset.sum_singleton, w954444 C h, w737988] at hle
    exact_mod_cast hle
  · set D := (w563048.V.w269440 w340002 (C.t - algebraMap w340002 Ω b))⁺ with hD
    have hsub : {v : w563048.V.v921748 w340002 Ω | ∃ e, C.Over v b e} ⊆ (D.support : Set (w563048.V.v921748 w340002 Ω)) := by
      rintro v ⟨e, h⟩
      rw [Finset.mem_coe, Finsupp.mem_support_iff, hD, w954444 C h]
      exact_mod_cast h.1.ne'
    have hfin := D.support.finite_toSet.subset hsub
    rw [hfin.encard_eq_coe_toFinset_card]
    have hle := w692868 (posPart_nonneg (w563048.V.w269440 w340002 (C.t - algebraMap w340002 Ω b))) hfin.toFinset
    rw [w737988] at hle
    have hcard : (hfin.toFinset.card : ℤ) ≤ ∑ v ∈ hfin.toFinset, D v := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
      refine Finset.sum_le_sum fun v w573381 => ?_
      obtain ⟨e, h⟩ := hfin.mem_toFinset.1 w573381
      rw [hD, w954444 C h]
      exact_mod_cast h.1
    exact_mod_cast hcard.trans hle
  · exact w563048.V.w842835 _ (fun P hP =>
        hw P (hP _ (Algebra.self_mem_adjoin_singleton w340002 C.t)))
      ⟨C.t, Algebra.self_mem_adjoin_singleton w340002 C.t, C.transcendental⟩

end w403962.w578840
