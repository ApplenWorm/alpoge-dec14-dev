import P.M03498
import P.M70313

noncomputable section

namespace w439130.w893729.w657597

open Module w902588 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace w337751

variable {K W W' : Type} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W']

theorem v947086 {V : ValuationSubring K} {G : Set W} {c : K} (hc : c ≠ 0) {s : V.ValueGroup}
    (hs : V.valuation c = s) (y : W) : y ∈ v509008 V s G ↔ c⁻¹ • y ∈ v509008 V 1 G := by
  have h0 : V.valuation c ≠ 0 := by simpa using hc
  constructor
  · intro h
    exact v981480 c⁻¹ (by rw [map_inv₀, hs, ← hs, inv_mul_cancel₀ h0]) h
  · intro h
    have := v981480 (γ' := s) c (by rw [mul_one, hs]) h
    rwa [smul_smul, mul_inv_cancel₀ hc, one_smul] at this

theorem w837297 {V : ValuationSubring K} {c : K} (hc : c ≠ 0) {s m : V.ValueGroup}
    (hs : V.valuation c = s) (a : K) : V.valuation (c⁻¹ * a) ≤ m ↔ V.valuation a ≤ m * s := by
  have h0 : V.valuation c ≠ 0 := by simpa using hc
  rw [map_mul, map_inv₀, hs]
  subst hs
  constructor
  · intro h
    calc V.valuation a = V.valuation c * ((V.valuation c)⁻¹ * V.valuation a) := by
          rw [mul_inv_cancel_left₀ h0]
      _ ≤ V.valuation c * m := mul_le_mul_right h _
      _ = m * V.valuation c := mul_comm _ _
  · intro h
    calc (V.valuation c)⁻¹ * V.valuation a ≤ (V.valuation c)⁻¹ * (m * V.valuation c) :=
          mul_le_mul_right h _
      _ = m := by rw [mul_comm m, inv_mul_cancel_left₀ h0]

end w337751

theorem w337751 : w038364 := by
  intro hSub L Ω K _ _ _ _ _ t x ht hx W W' _ _ _ _ _ G A' π
  have := hx.closed
  obtain ⟨G₀, S, w782660, hG₀⟩ := hSub L Ω K t x ht hx W G A'
  have hA' : ∀ V γ y, y ∈ v509008 V γ (G₀ : Set W) → y ∈ A' := fun V γ y h => ((hG₀ V γ y).mp h).1
  refine ⟨G₀.image π, v510590 K S, fun hG => ?_, fun A w hw M hk hA => ?_⟩
  · rw [Finset.coe_image, Submodule.span_image]
    congr 1
    apply le_antisymm
    · rw [Submodule.span_le]
      intro g hg
      exact hA' ⊤ 1 g (w033197 hg)
    · intro y hy
      have w986095 : y ∈ Submodule.span K (G : Set W) := hG ▸ Submodule.mem_top
      obtain ⟨f, hf⟩ := (Submodule.mem_span_finset).mp w986095
      have h1 : y ∈ v509008 (⊤ : ValuationSubring K) 1 (G : Set W) :=
        v674953.mpr ⟨f, fun g _ => (⊤ : ValuationSubring K).valuation_le_one ⟨f g, trivial⟩,
          hf.2.symm⟩
      have h2 : y ∈ v509008 (⊤ : ValuationSubring K) ((v115716 (v510590 K S) ⊤)⁻¹ * v115716 (v510590 K S) ⊤)
          (G : Set W) := by
        rwa [inv_mul_cancel₀ (w781220 _ _)]
      exact v361618 ((hG₀ ⊤ _ y).mpr ⟨hy, h2⟩)
  · unfold v155653
    have w056385 : w ∉ A ↔ π w ∉ A.map π := by
      refine not_congr ⟨fun h => ⟨w, h, rfl⟩, fun ⟨z, hz, e⟩ => ?_⟩
      have hd : w - z ∈ A' ⊓ LinearMap.ker π :=
        ⟨sub_mem hw (hA hz), by simp [LinearMap.mem_ker, e]⟩
      simpa using add_mem (hk hd) hz
    have key : ∀ V (a : K) (c : K), c ≠ 0 → V.valuation c = v115716 (v510590 K S) V →
        ((∃ z ∈ A.map π, a • π w + z ∈ v509008 V 1 ((G₀.image π : Finset W') : Set W')) ↔
          ∃ z ∈ A, (c⁻¹ * a) • w + z ∈ v509008 V 1 (G : Set W)) := by
      intro V a c hc w144612
      rw [Finset.coe_image]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, h⟩
        obtain ⟨y, hy, e⟩ := v622157 π h
        have hd : y - (a • w + z) ∈ A' ⊓ LinearMap.ker π :=
          ⟨sub_mem (hA' V 1 y hy) (add_mem (A'.smul_mem a hw) (hA hz)), by
            simp [LinearMap.mem_ker, e]⟩
        have hy' := ((hG₀ V 1 y).mp hy).2
        rw [one_mul, w439130.w893729.w657597.w337751.v947086 hc w144612] at hy'
        refine ⟨c⁻¹ • (z + (y - (a • w + z))), A.smul_mem _ (add_mem hz (hk hd)), ?_⟩
        convert hy' using 1
        simp only [smul_add, smul_sub, mul_smul]
        abel
      · rintro ⟨z, hz, h⟩
        refine ⟨π (c • z), ⟨c • z, A.smul_mem c hz, rfl⟩, ?_⟩
        have hy : a • w + c • z ∈ v509008 V 1 (G₀ : Set W) := by
          refine (hG₀ V 1 _).mpr ⟨add_mem (A'.smul_mem a hw) (hA (A.smul_mem c hz)), ?_⟩
          rw [one_mul, w439130.w893729.w657597.w337751.v947086 hc w144612]
          convert h using 1
          simp only [smul_add, smul_smul, inv_mul_cancel₀ hc, one_smul]
        have := v501117 π hy
        rw [map_add, map_smul] at this
        exact this
    constructor
    · rintro ⟨w405486, hst⟩
      refine ⟨w056385.mp w405486, fun V hV a => ?_⟩
      obtain ⟨c, hc, w144612⟩ := w828199 (v510590 K S) V
      rw [key V a c hc w144612, hst V hV, w962835, w439130.w893729.w657597.w337751.w837297 hc w144612]
    · rintro ⟨w405486, hst⟩
      refine ⟨w056385.mpr w405486, fun V hV a => ?_⟩
      obtain ⟨c, hc, w144612⟩ := w828199 (v510590 K S) V
      have := hst V hV (c * a)
      rw [key V _ c hc w144612, inv_mul_cancel_left₀ hc, w962835,
        ← w439130.w893729.w657597.w337751.w837297 hc w144612 (c * a), inv_mul_cancel_left₀ hc] at this
      exact this

end w439130.w893729.w657597
