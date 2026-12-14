import P.M89480
import P.M95360
import P.M96433

set_option autoImplicit false
noncomputable section
namespace w803620.w451569
open IntermediateField GT w955610 Set MvPolynomial

theorem w500014 (w401430 : w803620.w357598) (w102785 : w803620.w866873) : w803620.w485410 := by
  intro k F L _ _ _ _ _ _ _ _ K _ _ j w413455 w461042 ge fr τ σ _ _ _ _ w848696 u i z w269440 un tb
  obtain ⟨w726233, w204465, -, -, -, w398963⟩ := w102785 k F w461042 τ w848696 u i w269440
  let _ : Algebra k w848696 := ((algebraMap k F).codRestrict w848696 w726233.2).toAlgebra
  obtain ⟨L', _, _, _, _, j', fr'⟩ := w401430.2 k K w413455 (IsLocalRing.ResidueField w848696)
  obtain ⟨O, hc, hP, hs⟩ := w931903 j j' w848696 (fun _ => rfl) ⟨IsLocalRing.residue w848696, fun _ => rfl⟩
    (fun a h => (IsLocalRing.residue_eq_zero_iff a).2 ((w848696.valuation_lt_one_iff a).2 h))
    (w401430.1 k F L K j w413455 ge fr).2.1 (w401430.1 k _ L' K j' w413455 ge fr').2.1
  have E : w848696.valuation.IsEquiv (O.valuation.comap (algebraMap F L)) := Valuation.isEquiv_of_val_le_one (by
    intro x
    rw [w848696.valuation_le_one_iff, Valuation.comap_apply, O.valuation_le_one_iff, ← hc]
    rfl)
  have le : ∀ a b, w848696.valuation a ≤ w848696.valuation b ↔ O.valuation (algebraMap F L a) ≤ O.valuation (algebraMap F L b) := E
  have lt : ∀ a, w848696.valuation a < 1 ↔ O.valuation (algebraMap F L a) < 1 := fun a => by
    simpa only [map_one] using lt_iff_lt_of_le_iff_le (le 1 a)
  have w161593 : ∀ p ∈ Algebra.adjoin F (range j), ∃ a, O.valuation p = O.valuation (algebraMap F L a) := fun p hp => by
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (w968666 j hp)
    obtain ⟨a, -, e, -⟩ := hs _ c.support c _ (Module.Basis.ofVectorSpace k K).linearIndependent
    exact ⟨a, e⟩
  refine ⟨O, hc, ⟨w398686 w269440.1 (w013702.v042171 fr.1 fr.2 tb), (lt _).1 w269440.2.1, fun P P0 w573381 => ?_⟩,
    ⟨(map_ne_zero _).2 un.1, (lt _).1 un.2.1, fun x hx => ?_⟩, fun ι _ a f hf => ?_⟩
  · have w := (w398963 (IsLocalRing.ResidueField w848696) (IsLocalRing.residue w848696) (fun n => IsLocalRing.residue w848696 ⟨u n.1, w204465 _⟩)
      IsLocalRing.residue_surjective inferInstance (fun c => ⟨w726233.2 c, rfl⟩) fun n => ⟨w204465 _, rfl⟩).2
    obtain ⟨Q, rfl⟩ := exists_rename_eq_of_vars_subset_range P (Sum.map (Subtype.val : {n // n ≠ i} → τ) (id : σ → σ))
      (Sum.map_injective.2 ⟨Subtype.val_injective, Function.injective_id⟩) (by
        rintro (n | n) m
        · exact ⟨.inl ⟨n, fun e => w573381 (e ▸ m)⟩, rfl⟩
        · exact ⟨.inr n, rfl⟩)
    have := hP {n // n ≠ i} σ (fun n => ⟨u n.1, w204465 _⟩) z Q fun h => P0 (by
      rw [algebraicIndependent_iff.1 (w398686 w (w013702.v042171 fr'.1 fr'.2 tb)).1 Q h, map_zero])
    rw [aeval_rename, Sum.elim_comp_map]
    exact this
  · obtain ⟨p, hp, q, hq, rfl⟩ := mem_adjoin_iff_div.1 (fr.1.ge (mem_top (x := x)))
    obtain ⟨a, w986238⟩ := w161593 p hp
    obtain ⟨b, w779527⟩ := w161593 q hq
    have e : O.valuation (p / q) = O.valuation (algebraMap F L (a / b)) := by rw [map_div₀, map_div₀, map_div₀, w986238, w779527]
    rw [e] at hx ⊢
    exact (le _ _).1 (un.2.2 _ ((lt _).2 hx))
  · obtain ⟨a₀, h0, e, m⟩ := hs ι Finset.univ a f hf
    rw [e]
    refine le_antisymm ?_ (Finset.sup_le m)
    rcases h0 with rfl | ⟨l, rfl⟩
    · rw [map_zero, map_zero]; exact zero_le
    · exact w975473 O (algebraMap F L ∘ a) l

end w803620.w451569
