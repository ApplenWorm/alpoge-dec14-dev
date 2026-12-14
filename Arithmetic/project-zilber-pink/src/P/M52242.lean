import Mathlib
import P.M33870
import P.M96595
import P.M54518
import P.M28548
import P.M27635

namespace v648205

namespace w507089

open NumberField NumberField.InfinitePlace

noncomputable section

theorem w379231 (hH : w632576) (h₁ : w603684)
    (h₂ : w854414) {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L]
    [Algebra E L] [IsGalois E L] (ψ : Gal(L/E) →* ℂˣ) (hψ : Function.Injective ψ) {Q : ℕ}
    (hQ : Q.Prime) (w376242 : 2 < Q) {ζ : 𝓞 L} (hζ : IsPrimitiveRoot ζ Q)
    (w363334 : ∀ g : Gal(L/E), g • ζ = ζ → g = 1) :
    ∃ m₀ : Ideal (𝓞 E), m₀ ≠ ⊥ ∧ (∀ p : Ideal (𝓞 E), p.IsMaximal → (m₀ ≤ p ↔ w988379 E L p)) ∧
      ∀ m : Ideal (𝓞 E), m ≠ ⊥ → m ≤ m₀ → m ≤ Ideal.span {(Q : 𝓞 E)} →
        ∀ I : Ideal (𝓞 E), I ≠ ⊥ → IsCoprime I m →
          (w484103 E L ψ I = 1 ↔ w139705 E L m I ⊤) := by
  have hab : ∀ a b : Gal(L/E), a * b = b * a := fun a b =>
    hψ (by rw [map_mul, map_mul, mul_comm])
  have hc : IsCyclic Gal(L/E) := w154471 ψ hψ
  obtain ⟨m₀, hm₀, hsupp, w819974⟩ := h₁ E L hc
  refine ⟨m₀, hm₀, hsupp, ?_⟩
  intro m hm w172518 w710219
  have hidx : w618426 E L m = Module.finrank E L :=
    le_antisymm (h₂ E L m hm) (w819974 m hm w172518)
  have w919261 : ∀ p : Ideal (𝓞 E), p.IsMaximal → w988379 E L p → m ≤ p :=
    fun p hp hr => w172518.trans ((hsupp p hp).2 hr)
  have hsurj := w059555 h₁ hc m hm
  have w264725 : ∀ v : {v : InfinitePlace E // v.IsReal}, v ∈ w685162 E L := by
    intro v
    obtain ⟨w, hw⟩ := InfinitePlace.comap_surjective (K := L) (k := E) v.1
    simp only [w685162, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨w, hw, w235358 w376242 hζ w⟩
  have w300189 : ∀ c : 𝓞 E, w930419 E L m c → w484103 E L ψ (Ideal.span {c}) = 1 := by
    rintro c ⟨hc0, hc1, hcpos⟩
    have w645461 : c - 1 ∈ Ideal.span {(Q : 𝓞 E)} := w710219 hc1
    have hpos : ∀ w : InfinitePlace E, ∀ hw : w.IsReal, 0 < embedding_of_isReal hw (c : E) :=
      fun w hw => hcpos ⟨w, hw⟩ (w264725 ⟨w, hw⟩)
    have w245098 := w619657 hc0 w645461 hpos
    have hcop : IsCoprime (Ideal.span {c}) (Ideal.span {(Q : 𝓞 E)}) := by
      rw [Ideal.isCoprime_iff_add, Ideal.one_eq_top, Ideal.eq_top_iff_one]
      have h1 : (1 : 𝓞 E) = c + -(c - 1) := by ring
      rw [h1]
      exact Submodule.add_mem_sup (Ideal.subset_span rfl) (neg_mem w645461)
    have w477261 : Ideal.span {c} ≠ ⊥ := by
      rwa [Ne, Ideal.span_singleton_eq_bot]
    obtain ⟨g, hg1, hg2⟩ := w729339 ψ hQ hζ.pow_eq_one w477261 hcop
    have hN : Ideal.absNorm (Ideal.span {c}) % Q = 1 := by
      have h := (ZMod.natCast_eq_natCast_iff (Ideal.absNorm (Ideal.span {c})) 1 Q).1
        (by simpa using w245098)
      unfold Nat.ModEq at h
      rw [h]
      exact Nat.mod_eq_of_lt (by omega)
    have w462571 : ζ ^ Ideal.absNorm (Ideal.span {c}) = ζ := by
      calc ζ ^ Ideal.absNorm (Ideal.span {c})
          = ζ ^ (Q * (Ideal.absNorm (Ideal.span {c}) / Q) +
              Ideal.absNorm (Ideal.span {c}) % Q) := by rw [Nat.div_add_mod]
        _ = ζ := by rw [hN, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul, pow_one]
    have hg : g = 1 := w363334 g (hg2.trans w462571)
    rw [hg1, hg, map_one, Units.val_one]
  refine w333165 ψ hψ hm w919261 hidx hsurj ?_
  intro I hI hIm hrel
  obtain ⟨a, b, A, B, ha, hb, hA, hB, w106705, w536209, heq⟩ := hrel
  rw [Ideal.mul_top] at heq
  have hsa : Ideal.span {a} ≠ ⊥ := by rw [Ne, Ideal.span_singleton_eq_bot]; exact ha.1
  have w718680 : Ideal.span {b} ≠ ⊥ := by rw [Ne, Ideal.span_singleton_eq_bot]; exact hb.1
  have hnA : Ideal.relNorm (𝓞 E) A ≠ ⊥ := by rwa [Ne, Ideal.relNorm_eq_bot_iff]
  have hnB : Ideal.relNorm (𝓞 E) B ≠ ⊥ := by rwa [Ne, Ideal.relNorm_eq_bot_iff]
  have key := congrArg (w484103 E L ψ) heq
  rw [w782079 ψ (mul_ne_zero hsa hnA) hI, w782079 ψ hsa hnA,
    w782079 ψ w718680 hnB, w300189 a ha, w300189 b hb, w979634 hab ψ w919261 hA w106705,
    w979634 hab ψ w919261 hB w536209] at key
  simpa using key

end

end w507089

end v648205
