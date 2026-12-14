import P.M94421

noncomputable section
namespace w439130.v240138.w478512
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential IsLocalRing
open w285463 w285463.v861911 w285463.v296206

theorem w256891 (h : w185475) : w576900 := by
  intro K L _ _ _ _ _ _ Φ Φ' d S S' hO U hU
  let W : ValuationSubring K := U.comap (algebraMap K L)
  have w085426 : w652623 W U := fun _ => Iff.rfl
  have rat : ∀ V : ValuationSubring L, (∀ a ∈ W, algebraMap K L a ∈ V) → v542217 V := fun V hV q => by
    rw [← map_ratCast (algebraMap K L)]
    exact hV _ ((w085426 _).1 (by rw [map_ratCast]; exact hU q))
  have hW : v542217 W := fun q => (w085426 _).1 (by rw [map_ratCast]; exact hU q)
  obtain ⟨j, hj, η, γ, w482921, eη, up⟩ := h.w620734 K L Φ d S W U hW w085426
  obtain ⟨s, γ', sU, ⟨x₀, m₀, d₀⟩, low⟩ := h.w267447 K L Φ' d S' U hU
  have le : ∀ V a a', S.v074912 V a → S'.v074912 V a' → (S.Le S' V ↔ V.valuation a ≤ V.valuation a') :=
    fun V a a' p p' => (h.w500210 L V _ _ _ _ _ a Φ.pos S.w253090 p).2 _ _ _ _ _ a' Φ'.pos S'.w253090 p'
  have n' : γ' ≠ 0 := (low U hU sU).1.1
  have mem : ∀ V : ValuationSubring L, η / γ' ^ j ∈ V ↔ V.valuation η ≤ V.valuation γ' ^ j := fun V => by
    rw [← V.valuation_le_one_iff, map_div₀, map_pow, div_le_one₀ (pow_pos (zero_lt_iff.2 (by simpa using n')) _)]
  rw [le U γ γ' w482921 (low U hU sU).1, ← pow_le_pow_iff_left₀ zero_le zero_le hj.ne', ← eη, ← mem]
  refine h.w505963 K L W hW U s _ w085426 sU ⟨x₀, m₀, fun a => d₀ ?_⟩ (fun O o w232236 => ?_) fun V sV x m mv => ?_
  · obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one K x₀
      (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible a.isIntegral))
    exact d.map_algebraMap c
  · obtain ⟨a, w537118, la⟩ := up O fun a _ => o a
    exact (mem O).2 (la.trans (pow_le_pow_left₀ zero_le
      ((le O a γ' w537118 (low O (rat O fun a _ => o a) w232236).1).1 (hO O o)) j))
  · have c : ∀ a ∈ W, algebraMap K L a ∈ V.V := fun a => (V.above a).2
    obtain ⟨a, w537118, la⟩ := up V.V c
    obtain ⟨b, v, w582664, lb⟩ := h.w529453 K L Φ d S V.V (rat _ c)
    obtain ⟨w287158, w269440, -⟩ := h.derive K L W hW d (fun e => d₀ (by simp [e])) V x mv
    have := (V.V.valuation_le_one_iff _).2 (w269440 v)
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (by simpa using w287158))] at this
    refine (mem _).2 (la.trans (pow_le_pow_left₀ zero_le ?_ j))
    exact ((h.w500210 L _ _ _ _ _ _ a Φ.pos S.w253090 w537118).1 b w582664).trans_le
      (lb.trans (this.trans ((low _ (rat _ c) sV).2 x m)))

end w439130.v240138.w478512
