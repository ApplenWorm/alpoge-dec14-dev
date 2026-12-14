import P.M00801

noncomputable section
namespace w439130.v240138.w235301
open IsLocalRing Polynomial w563048.V

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K}

theorem w051795 {S : Set L} {U : ValuationSubring L} (h : (U : Set L) = S) : v954721 S = U := by
  have e : ∃ U : ValuationSubring L, (U : Set L) = S := ⟨U, h⟩
  rw [v954721, dif_pos e]; exact SetLike.coe_injective (e.choose_spec.trans h.symm)

theorem w700223 (b : v782116 L W) : ∃ U : ValuationSubring L, b.ring = U ∧ ∀ x,
    (x ∈ U ↔ x ∈ b.1.V ∧ b.2.1 (b.1.v040221 x) ≤ 1) ∧
      (U.valuation x < 1 ↔ x ∈ b.1.V ∧ b.2.1 (b.1.v040221 x) < 1) := by
  obtain ⟨V, P⟩ := b
  obtain ⟨U, hU⟩ := w656795 V.V (residue V.V) (fun a ha => by
      rw [← V.w932263, V.w149667 a.2, v893886]; exact ⟨a.2, .inr ha⟩) P.1
  have hm : ∀ x, (x ∈ U ↔ x ∈ V.V ∧ P.1 (V.v040221 x) ≤ 1) := fun x => by
    rw [(hU x).1]
    exact ⟨fun ⟨h, h'⟩ => ⟨h, by rwa [V.w201312 h]⟩,
      fun ⟨h, h'⟩ => ⟨h, by rwa [V.w201312 h] at h'⟩⟩
  refine ⟨U, w051795 (Set.ext fun x => hm x), fun x => ⟨hm x, ?_⟩⟩
  rw [(hU x).2]
  exact ⟨fun ⟨h, h'⟩ => ⟨h, by rwa [V.w201312 h]⟩,
    fun ⟨h, h'⟩ => ⟨h, by rwa [V.w201312 h] at h'⟩⟩

theorem w983953 [IsAlgClosed (ResidueField W)] (b : v782116 L W) [w523590 (ResidueField W) b.1.v760515] :
    w652623 W b.ring ∧ ∀ x, ¬ w492574 K b.ring x ∧ (x ∈ b.ring ↔ x ∈ b.1.V ∧ b.2.1 (b.1.v040221 x) ≤ 1) ∧
      (b.ring.valuation x < 1 ↔ x ∈ b.1.V ∧ b.2.1 (b.1.v040221 x) < 1) := by
  obtain ⟨U, hb, hU⟩ := w700223 b
  rw [hb]
  refine ⟨fun a => ⟨fun h => (b.1.above a).1 ((hU _).1.1 h).1, fun h => ?_⟩,
    fun x => ⟨fun ⟨hx, hm⟩ => ?_, (hU x).1, (hU x).2⟩⟩
  · lift a to W using h
    refine (hU _).1.2 ⟨(b.1.above a).2 a.2, ?_⟩
    rw [b.1.w369072]; exact w425345 b.2 _
  · obtain ⟨hxV, hxP⟩ := (hU x).1.1 hx
    obtain ⟨a, ha⟩ := residue_surjective (b.2.ev (b.1.v040221 x))
    have w611282 := (b.1.above a).2 a.2
    have hlt : U.valuation (x - algebraMap K L a) < 1 := by
      refine (hU _).2.2 ⟨sub_mem hxV w611282, ?_⟩
      rw [b.1.w286203 hxV w611282, b.1.w369072, ha]; exact b.2.w350113 hxP
    exact absurd (hm a) (not_le.2 hlt)

theorem w004528 [IsAlgClosed K] [w523590 K L] (Q : v921748 K L) : ∃ U : ValuationSubring L, w404988 W Q = U ∧ ∀ x,
    (x ∈ U ↔ Q.1 x ≤ 1 ∧ Q.ev x ∈ W) ∧
      (U.valuation x < 1 ↔ Q.1 x ≤ 1 ∧ W.valuation (Q.ev x) < 1) := by
  obtain ⟨φ, hφ⟩ := Q.w465004
  obtain ⟨U, hU⟩ := w656795 Q.1.valuationSubring φ (fun a ha => by
      rw [hφ, Q.w406644 ((Valuation.mem_valuationSubring_iff _ _).1 a.2)]
      have h1 : 1 < Q.1 (a : L)⁻¹ := not_le.1 fun h => ha ((Valuation.mem_valuationSubring_iff _ _).2 h)
      rw [map_inv₀] at h1
      rcases eq_or_ne (Q.1 a) 0 with h0 | h0
      · rw [h0]; exact zero_lt_one
      · exact (one_lt_inv₀ (zero_lt_iff.2 h0)).1 h1) W.valuation
  have hm : ∀ x, (x ∈ U ↔ Q.1 x ≤ 1 ∧ Q.ev x ∈ W) := fun x => by
    rw [(hU x).1]
    exact ⟨fun ⟨h, h'⟩ => ⟨h, by rwa [hφ, W.valuation_le_one_iff] at h'⟩,
      fun ⟨h, h'⟩ => ⟨h, by rwa [hφ, W.valuation_le_one_iff]⟩⟩
  refine ⟨U, w051795 (Set.ext fun x => hm x), fun x => ⟨hm x, ?_⟩⟩
  rw [(hU x).2]
  exact ⟨fun ⟨h, h'⟩ => ⟨h, by rwa [hφ] at h'⟩, fun ⟨h, h'⟩ => ⟨h, by rwa [hφ]⟩⟩

theorem w955008 [IsAlgClosed K] [w523590 K L] (Q : v921748 K L) : w652623 W (w404988 W Q) ∧ ∀ x, ¬ w492574 K (w404988 W Q) x ∧
    (x ∈ w404988 W Q ↔ Q.1 x ≤ 1 ∧ Q.ev x ∈ W) ∧
    ((w404988 W Q).valuation x < 1 ↔ Q.1 x ≤ 1 ∧ W.valuation (Q.ev x) < 1) := by
  obtain ⟨U, hs, hU⟩ := w004528 (W := W) Q
  rw [hs]
  refine ⟨fun a => ?_, fun x => ⟨fun ⟨hx, hm⟩ => ?_, (hU x).1, (hU x).2⟩⟩
  · rw [(hU _).1, Q.w362701 (f := algebraMap K L a) (a := a) (by simp)]
    exact ⟨fun h => h.2, fun h => ⟨w425345 Q a, h⟩⟩
  · obtain ⟨hxQ, -⟩ := (hU x).1.1 hx
    have hlt : U.valuation (x - algebraMap K L (Q.ev x)) < 1 := by
      refine (hU _).2.2 ⟨(Q.w350113 hxQ).le, ?_⟩
      rw [(Q.w406644 (Q.w350113 hxQ).le).2 (Q.w350113 hxQ), map_zero]; exact zero_lt_one
    exact absurd (hm _) (not_le.2 hlt)

end w439130.v240138.w235301
