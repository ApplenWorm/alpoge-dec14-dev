import P.M42263

noncomputable section

namespace w439130.w285463



namespace w421549

open w705092 KaehlerDifferential PiTensorProduct
open scoped LaurentSeries

theorem v973109 {K L : Type} [Field K] [Field L] (f : K →+* L) (W : ValuationSubring K) :
    ∃ O : ValuationSubring L, O.comap f = W := by
  obtain ⟨O, hle, hloc⟩ := (W.toLocalSubring.map f).exists_le_valuationSubring
  refine ⟨O, ?_⟩
  ext x
  rw [ValuationSubring.mem_comap]
  constructor
  · intro hx
    by_contra hxW
    have hinv : x⁻¹ ∈ W := (W.mem_or_inv_mem x).resolve_left hxW
    have hx0 : x ≠ 0 := by rintro rfl; exact hxW W.zero_mem
    let y : (W.toLocalSubring.map f).toSubring := ⟨f x⁻¹, Subring.mem_map.mpr ⟨x⁻¹, hinv, rfl⟩⟩
    have hu : IsUnit (Subring.inclusion hle y) := isUnit_iff_exists_inv.mpr
      ⟨⟨f x, hx⟩, Subtype.ext (by
        change f x⁻¹ * f x = 1
        rw [← map_mul, inv_mul_cancel₀ hx0, map_one])⟩
    obtain ⟨z, hz⟩ := isUnit_iff_exists_inv.mp (isUnit_of_map_unit _ y hu)
    obtain ⟨w, hw, hwz⟩ := Subring.mem_map.mp z.2
    have h1 : f (x⁻¹ * w) = f 1 := by
      rw [map_mul, hwz, map_one]
      exact congrArg Subtype.val hz
    have h2 : x = w := (inv_mul_eq_one₀ hx0).mp (f.injective h1)
    exact hxW (h2 ▸ hw)
  · intro hx
    exact hle (Subring.mem_map.mpr ⟨x, hx, rfl⟩)

end w421549

theorem w421549 : w346543 := by
  intro b powers chain F K _ _ _ _ hK j t m hz ht hm v s
  have : PerfectField F := PerfectField.ofCharZero
  have w498694 : v510282 F K := hK.1
  have : FiniteDimensional (IntermediateField.adjoin F ({t} : Set K)) K :=
    (b.w572472 F K w498694).1 t ht
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have : CharZero (IntermediateField.adjoin F ({t} : Set K)) :=
    RingHom.charZero (algebraMap (IntermediateField.adjoin F ({t} : Set K)) K)
  have hsep : w903725 F t := ⟨ht, Algebra.IsSeparable.of_integral _ _⟩
  obtain ⟨hbij, w728137⟩ := powers F K w498694 t m hsep
  have hD := (b.w572472 F K w498694).2.2 t hsep
  obtain ⟨w378312, hch⟩ := chain F K hK j t m hz ht hm
  choose d hd using fun u : K => hD.2 (KaehlerDifferential.D F K u)
  have w593734 : ∀ c u : K, s • v440608 F m (KaehlerDifferential.D F K t) =
      c • v440608 F m (u⁻¹ • KaehlerDifferential.D F K u) ↔ s = c * (u⁻¹ * d u) ^ m := by
    intro c u
    have e1 : u⁻¹ • KaehlerDifferential.D F K u = (u⁻¹ * d u) • KaehlerDifferential.D F K t := by
      rw [← hd u, smul_smul]
    have e2 : v440608 F m ((u⁻¹ * d u) • KaehlerDifferential.D F K t) =
        (u⁻¹ * d u) ^ m • v440608 F m (KaehlerDifferential.D F K t) := by
      have := w728137 fun _ => u⁻¹ * d u
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
      exact this
    rw [e1, e2, smul_smul]
    exact hbij.1.eq_iff
  have w362322 : ∀ u : K, j (u⁻¹ * d u) * LaurentSeries.derivative F (j t) =
      LaurentSeries.derivative F (j u) / j u := by
    intro u
    rw [(hch u (d u)).mp (hd u).symm, map_mul, map_inv₀, div_eq_inv_mul, mul_assoc]
  obtain ⟨g, hg⟩ : ∃ g, w705092.w782387 F K g := ⟨_, ((b.w290286 F K).1 _).2 ⟨hK, rfl⟩⟩
  have w005232 : ∀ u : K, j u ∈ Subfield.closure (w705092.w801563 j : Set (LaurentSeries F)) := by
    intro u
    obtain ⟨c, hc0, hc, hcu⟩ := (b.w658876 F K g j hg hz).2.2 u
    have h1 : j c ∈ w705092.w801563 j := ((b.w160900 F K g j hg hz).1 _).2 ⟨c, hc, rfl⟩
    have h2 : j (c * u) ∈ w705092.w801563 j :=
      ((b.w160900 F K g j hg hz).1 _).2 ⟨_, hcu, rfl⟩
    have hjc : j c ≠ 0 := (map_ne_zero j).mpr hc0
    have : j u = j (c * u) / j c := by rw [map_mul]; field_simp
    rw [this]
    exact Subfield.div_mem _ (Subfield.subset_closure h2) (Subfield.subset_closure h1)
  have hrange : ∀ y ∈ Subfield.closure (w705092.w801563 j : Set (LaurentSeries F)),
      ∃ u, j u = y := by
    have hsub : (w705092.w801563 j : Set (LaurentSeries F)) ⊆
        (j : K →+* (LaurentSeries F)).fieldRange := by
      have hle : w705092.w801563 j ≤ j.range :=
        Algebra.adjoin_le (by rintro _ ⟨f, -, rfl⟩; exact ⟨f, rfl⟩)
      intro y hy
      obtain ⟨u, rfl⟩ := hle hy
      exact ⟨u, rfl⟩
    intro y hy
    exact (Subfield.closure_le.mpr hsub) hy
  have hjs : ∀ a : F,
      (j : K →+* (LaurentSeries F)) (algebraMap F K a) = algebraMap F (LaurentSeries F) a :=
    fun a => j.commutes a
  constructor
  · intro hI W hW
    obtain ⟨O, hO⟩ := w421549.v973109 (j : K →+* (LaurentSeries F)) W
    have w430579 : ∀ a, algebraMap F (LaurentSeries F) a ∈ O ↔ v a ≤ 1 := by
      intro a
      rw [← hW a, ← hO, ValuationSubring.mem_comap, hjs]
    obtain ⟨y, hy, hle⟩ := hI O w430579
    obtain ⟨u, rfl⟩ := hrange y hy
    rw [← map_pow O.valuation, ValuationSubring.valuation_le_iff, ← w362322] at hle
    obtain ⟨a, ha⟩ := hle
    have w866059 : LaurentSeries.derivative F (j t) ^ m ≠ 0 := pow_ne_zero _ w378312
    have hsa : j s = a * j (u⁻¹ * d u) ^ m := by
      apply mul_right_cancel₀ w866059
      rw [← ha, mul_pow, mul_assoc]
    by_cases hl : u⁻¹ * d u = 0
    · refine ⟨0, W.zero_mem, u, ?_⟩
      rw [w593734, zero_mul]
      rw [hl, map_zero, zero_pow hm.ne', mul_zero] at hsa
      exact (map_eq_zero j).mp hsa
    · refine ⟨s / (u⁻¹ * d u) ^ m, ?_, u, ?_⟩
      · rw [← hO, ValuationSubring.mem_comap]
        have hjl : j (u⁻¹ * d u) ^ m ≠ 0 := pow_ne_zero _ ((map_ne_zero j).mpr hl)
        have : (j : K →+* (LaurentSeries F)) (s / (u⁻¹ * d u) ^ m) = a := by
          change j (s / (u⁻¹ * d u) ^ m) = a
          rw [map_div₀, map_pow, hsa]
          exact mul_div_cancel_right₀ _ hjl
        rw [this]
        exact a.2
      · rw [w593734]
        exact (div_mul_cancel₀ s (pow_ne_zero _ hl)).symm
  · intro hL O hO
    have hW : ∀ a, algebraMap F K a ∈ O.comap (j : K →+* (LaurentSeries F)) ↔ v a ≤ 1 := by
      intro a
      rw [ValuationSubring.mem_comap, hjs]
      exact hO a
    obtain ⟨c, hc, u, he⟩ := hL _ hW
    rw [w593734] at he
    refine ⟨j u, w005232 u, ?_⟩
    have : j s * LaurentSeries.derivative F (j t) ^ m =
        j c * (LaurentSeries.derivative F (j u) / j u) ^ m := by
      rw [he, ← w362322, map_mul, map_pow, mul_pow]
      ring
    rw [this, map_mul, map_pow]
    exact mul_le_of_le_one_left' ((O.valuation_le_one_iff _).mpr
      (ValuationSubring.mem_comap.mp hc))

end w439130.w285463
