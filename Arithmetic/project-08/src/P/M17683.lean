module
public import P.M84773
public import P.M85986
public import P.M41288
public import P.M93200

@[expose] public section

noncomputable section
namespace w439130.w843312
namespace w886786

open Polynomial IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem w858252 (hK : w387988.w897473.w030724 k K) {D : Derivation k K K} {t : K}
    (ht : D t = 1) : Transcendental k t := by
  intro halg
  obtain ⟨c, hc⟩ := hK.2 t halg
  rw [← hc, Derivation.map_algebraMap] at ht
  exact zero_ne_one ht

theorem w816212 [CharZero k] (hK : w106222 k K) {w : K} (hw : Transcendental k w)
    (D : Derivation k K K) (u : K) : D u = w189505 k K w u * D w := by
  have := w600824.w688857 hK w hw
  obtain ⟨w713276, -⟩ := w666997.w738760 hw
  have h := congrArg D.liftKaehlerDifferential (w666997.w355651 hw w713276 u)
  simpa [Derivation.liftKaehlerDifferential_comp_D] using h

theorem w108189 {V : ValuationSubring K} {x : K} (hx : V.valuation x < 1) : (1 + x)⁻¹ ∈ V := by
  rw [← V.valuation_le_one_iff, map_inv₀, Valuation.map_one_add_of_lt _ hx, inv_one]

end w886786

open w886786 in
theorem w637748 : w886786 := by
  intro hU w468990 w646408 hCF k K _ _ _ _ hK D t w378312 A _ s hs V hV
  have hCK := hCF k K hK
  have ht : Transcendental k t := w858252 hK w378312
  have hfin := w600824.w688857 hCK t ht
  by_cases hx : ∃ x : K, x ∉ V
  · obtain ⟨π, hπ⟩ := hU k K t ht hfin V hV hx
    have w628411 := w867230.w437477 hV hπ
    have w372603 : D π ≠ 0 := by
      intro h0
      have h := w816212 hCK w628411 D t
      rw [h0, mul_zero, w378312] at h
      exact one_ne_zero h
    have hu : D (1 + π) = D π := by simp
    have hlt : V.valuation π < 1 := (hπ.2.2 π hπ.1).2 ⟨1, V.one_mem, (mul_one π).symm⟩
    have w093242 : ∀ a, s a / D π ∈ V := by
      intro a
      have hreg : w716075 k K V (s a • KaehlerDifferential.D k K t) :=
        (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 (hs a) V) hV
      have h := (w646408 w468990 k K t ht hfin V π hV hπ (s a)).1 hreg
      rwa [w816212 hCK ht D π, w378312, mul_one]
    obtain ⟨c, w093242, w890153⟩ : ∃ c : A → K, (∀ a, c a ∈ V) ∧ ∀ a, s a = c a * D π :=
      ⟨fun a => s a / D π, w093242, fun a => (div_mul_cancel₀ _ w372603).symm⟩
    refine ⟨1 + π, V.add_mem _ _ V.one_mem hπ.1, w108189 hlt, hu ▸ w372603, fun a => ?_, ?_⟩
    · rw [hu, w890153 a, mul_div_cancel_right₀ _ w372603]
      exact w093242 a
    · intro a b
      have he : ∀ a, w189505 k K π (c a) ∈ V := fun a => w468990 k K t ht hfin V π hV hπ (c a) (w093242 a)
      have hW : s a * D (s b) - s b * D (s a) =
          D π ^ 3 * (c a * w189505 k K π (c b) - c b * w189505 k K π (c a)) := by
        simp only [w890153, Derivation.leibniz, smul_eq_mul, w816212 hCK w628411 D (c a),
          w816212 hCK w628411 D (c b)]
        ring
      rw [hu, hW, mul_div_cancel_left₀ _ (pow_ne_zero 3 w372603)]
      exact V.sub_mem (V.mul_mem _ _ (w093242 a) (he b)) (V.mul_mem _ _ (w093242 b) (he a))
  · push Not at hx
    exact ⟨t, hx t, hx _, by rw [w378312]; exact one_ne_zero, fun _ => hx _, fun _ _ => hx _⟩

end w439130.w843312
