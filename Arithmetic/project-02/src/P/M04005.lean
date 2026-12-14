import P.M31453
import P.M69798

noncomputable section
namespace w439130.v240138
open w563048.V IsLocalRing Polynomial IntermediateField Module w558538

theorem w513005 (h : w380274) : Frame := by
  intro K L _ _ _ _ _ _ W hW f hf
  classical
  have cl := h.closure K L W hW f hf
  haveI : Fintype (w037300 W f) := cl.1.fintype
  haveI : FiniteDimensional K⟮f⟯ L := w275895 hf
  obtain ⟨Λ⟩ := w288574 h hW hf
  have hcard := v547014 h hW hf Λ
  let w564077 := Basis.mk (v255836 h hW hf Λ) (v237384 h hW hf Λ).ge
  let e := Fintype.equivFinOfCardEq hcard
  let β := w564077.reindex e
  have hβ : ∀ a, β a = Λ.b (e.symm a) := fun a => by simp [β, w564077]
  have w393177 : ∀ a, β a ∈ w163803 W.toSubring f := fun a => hβ a ▸ Λ.mem _
  have w734129 : ∀ x, (∀ V ∈ w037300 W f, x ∈ V.V) → ∀ a, ∀ V ∈ w037300 W f, (β.repr x a : L) ∈ V.V := by
    intro x hx a V hV
    rw [Basis.repr_reindex_apply]
    have ex : ∑ i, (w564077.repr x i : L) * Λ.b i = x := by
      conv_rhs => rw [← w564077.sum_repr x]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, IntermediateField.algebraMap_apply, Basis.mk_apply]
    exact v812463 h hW hf Λ (a := fun i => (w564077.repr x i : L)) (fun i => (w564077.repr x i).2)
      (fun V hV => by rw [ex]; exact hx V hV) _ V hV
  refine ⟨?_, w502806 h hW hf, ?_⟩
  · rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype, ← hcard, Fintype.card_sigma]
    exact Finset.sum_congr rfl fun V _ => by rw [Fintype.card_fin, Λ.rank]
  choose p hp hpW using fun a a' => cl.2.2.2.2.2.1 _ (mul_mem (w393177 a) (w393177 a'))
  let P : Matrix (Fin (finrank K⟮f⟯ L)) (Fin (finrank K⟮f⟯ L)) K[X] := Matrix.of p
  have w557112 : aeval f P.det = ((Matrix.of fun a c => Algebra.trace K⟮f⟯ L (β a * β c)).det : L) := by
    rw [AlgHom.map_det, ← IntermediateField.algebraMap_apply, RingHom.map_det]
    congr 1
    refine Matrix.ext fun a c => ?_
    simp only [AlgHom.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      IntermediateField.algebraMap_apply, P]
    exact (hp a c).symm
  obtain ⟨w105420, hV0⟩ := cl.2.1
  have u := w305521 h hW hf β w393177 w734129 w105420 hV0
  rw [← w557112] at u
  have hW' := (w949280 h hW hV0 _).1 ((w105420.V.valuation_le_one_iff _).1 u.le)
  obtain ⟨i, hi⟩ : ∃ i, ¬ W.valuation (P.det.coeff i) < 1 := by
    by_contra hc
    push_neg at hc
    exact ((w721925 h hW hf hV0 hW').2 hc).ne u
  have v1 : W.valuation (P.det.coeff i) = 1 :=
    le_antisymm ((W.valuation_le_one_iff _).2 (hW' i)) (not_lt.1 hi)
  have c0 : P.det.coeff i ≠ 0 := fun z => by rw [z, map_zero] at v1; exact zero_ne_one v1
  exact ⟨β, P, i, w393177, fun a a' => hp a a', ⟨c0, (w925634 W c0).1 v1⟩, w734129⟩

end w439130.v240138
