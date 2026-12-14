import Mathlib
import P.M33870
import P.M96595

namespace v648205

namespace w507089

namespace v043024

open NumberField NumberField.InfinitePlace Filter Topology

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {m : Ideal (𝓞 K)}

theorem w509951 (m : Ideal (𝓞 K)) : w930419 K M m 1 := by
  refine ⟨one_ne_zero, by simp, fun v _ => ?_⟩
  simp

theorem w930419.mul {a b : 𝓞 K} (ha : w930419 K M m a) (hb : w930419 K M m b) :
    w930419 K M m (a * b) := by
  obtain ⟨ha0, w350689, w702062⟩ := ha
  obtain ⟨w055743, hb1, w743982⟩ := hb
  refine ⟨mul_ne_zero ha0 w055743, ?_, fun v w573381 => ?_⟩
  · have e : a * b - 1 = (a - 1) * b + (b - 1) := by ring
    rw [e]
    exact add_mem (Ideal.mul_mem_right _ _ w350689) hb1
  · have := mul_pos (w702062 v w573381) (w743982 v w573381)
    simpa [map_mul] using this

theorem w988437 (I : Ideal (𝓞 K)) : w139705 K M m I I := by
  refine ⟨1, 1, ⊤, ⊤, w509951 m, w509951 m, top_ne_bot, top_ne_bot, ?_, ?_, rfl⟩ <;>
  · rw [← Ideal.one_eq_top]; exact isCoprime_one_left

theorem w347216 {I J : Ideal (𝓞 K)} (h : w139705 K M m I J) : w139705 K M m J I := by
  obtain ⟨a, b, A, B, ha, hb, hA, hB, w970366, w536415, he⟩ := h
  exact ⟨b, a, B, A, hb, ha, hB, hA, w536415, w970366, he.symm⟩

theorem w200502 {I J L : Ideal (𝓞 K)} (h₁ : w139705 K M m I J)
    (h₂ : w139705 K M m J L) : w139705 K M m I L := by
  obtain ⟨a, b, A, B, ha, hb, hA, hB, w970366, w536415, he⟩ := h₁
  obtain ⟨c, d, C, D, hc, hd, hC, hD, w772902, w643909, w681963⟩ := h₂
  refine ⟨a * c, b * d, A * C, B * D, w930419.mul ha hc, w930419.mul hb hd, mul_ne_zero hA hC, mul_ne_zero hB hD,
    w970366.mul_left w772902, w536415.mul_left w643909, ?_⟩
  rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton,
    map_mul, map_mul]
  calc Ideal.span {a} * Ideal.span {c} * (Ideal.relNorm (𝓞 K) A * Ideal.relNorm (𝓞 K) C) * I
      = (Ideal.span {a} * Ideal.relNorm (𝓞 K) A * I) * (Ideal.span {c} * Ideal.relNorm (𝓞 K) C) := by
        ring
    _ = (Ideal.span {b} * Ideal.relNorm (𝓞 K) B * J) * (Ideal.span {c} * Ideal.relNorm (𝓞 K) C) := by
        rw [he]
    _ = (Ideal.span {b} * Ideal.relNorm (𝓞 K) B) * (Ideal.span {c} * Ideal.relNorm (𝓞 K) C * J) := by
        ring
    _ = (Ideal.span {b} * Ideal.relNorm (𝓞 K) B) * (Ideal.span {d} * Ideal.relNorm (𝓞 K) D * L) := by
        rw [w681963]
    _ = Ideal.span {b} * Ideal.span {d} * (Ideal.relNorm (𝓞 K) B * Ideal.relNorm (𝓞 K) D) * L := by
        ring

theorem w038149 {I J I' J' : Ideal (𝓞 K)} (h : w139705 K M m I J)
    (h' : w139705 K M m I' J') : w139705 K M m (I * I') (J * J') := by
  obtain ⟨a, b, A, B, ha, hb, hA, hB, w970366, w536415, he⟩ := h
  obtain ⟨c, d, C, D, hc, hd, hC, hD, w772902, w643909, w681963⟩ := h'
  refine ⟨a * c, b * d, A * C, B * D, w930419.mul ha hc, w930419.mul hb hd, mul_ne_zero hA hC, mul_ne_zero hB hD,
    w970366.mul_left w772902, w536415.mul_left w643909, ?_⟩
  rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton,
    map_mul, map_mul]
  calc Ideal.span {a} * Ideal.span {c} * (Ideal.relNorm (𝓞 K) A * Ideal.relNorm (𝓞 K) C) * (I * I')
      = (Ideal.span {a} * Ideal.relNorm (𝓞 K) A * I) * (Ideal.span {c} * Ideal.relNorm (𝓞 K) C * I') := by
        ring
    _ = (Ideal.span {b} * Ideal.relNorm (𝓞 K) B * J) * (Ideal.span {d} * Ideal.relNorm (𝓞 K) D * J') := by
        rw [he, w681963]
    _ = Ideal.span {b} * Ideal.span {d} * (Ideal.relNorm (𝓞 K) B * Ideal.relNorm (𝓞 K) D) * (J * J') := by
        ring

theorem w530772 {I J L : Ideal (𝓞 K)} (hL : L ≠ ⊥)
    (h : w139705 K M m (I * L) (J * L)) : w139705 K M m I J := by
  obtain ⟨a, b, A, B, ha, hb, hA, hB, w970366, w536415, he⟩ := h
  refine ⟨a, b, A, B, ha, hb, hA, hB, w970366, w536415, ?_⟩
  rw [← mul_assoc, ← mul_assoc] at he
  exact mul_right_cancel₀ hL he

theorem w272714 {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥ ∧ IsCoprime I m) (w513829 : J ≠ ⊥ ∧ IsCoprime J m) :
    I * J ≠ ⊥ ∧ IsCoprime (I * J) m :=
  ⟨mul_ne_zero hI.1 w513829.1, hI.2.mul_left w513829.2⟩

theorem w067565 (m : Ideal (𝓞 K)) : (⊤ : Ideal (𝓞 K)) ≠ ⊥ ∧ IsCoprime (⊤ : Ideal (𝓞 K)) m := by
  refine ⟨top_ne_bot, ?_⟩
  rw [← Ideal.one_eq_top]
  exact isCoprime_one_left

theorem w901511 {a : 𝓞 K} (ha : a ≠ 0) (h1 : a - 1 ∈ m) :
    Ideal.span {a} ≠ ⊥ ∧ IsCoprime (Ideal.span {a}) m := by
  refine ⟨by simpa [Ideal.span_singleton_eq_bot] using ha, ?_⟩
  rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one]
  have e : (1 : 𝓞 K) = a + -(a - 1) := by ring
  rw [e]
  exact Submodule.mem_sup.mpr ⟨a, Ideal.mem_span_singleton_self a, -(a - 1), m.neg_mem h1, rfl⟩

end v043024

end w507089

end v648205
