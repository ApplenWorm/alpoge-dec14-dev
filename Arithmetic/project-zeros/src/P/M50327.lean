import Mathlib
import P.M33870
import P.M96595
import P.M02300
import P.M31908
import P.M87460

namespace v648205

namespace w507089

open NumberField NumberField.InfinitePlace

noncomputable section

private theorem w994848 {K E L L' : Type} [Field K] [NumberField K] [Field E]
    [NumberField E] [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra K E]
    [Algebra E L'] [Algebra K L] (hcx : ∀ w : InfinitePlace L', w.IsComplex)
    (m : Ideal (𝓞 K)) (w597002 : Ideal (𝓞 E)) (w681542 : w597002 ≤ m.map (algebraMap (𝓞 K) (𝓞 E)))
    (a : 𝓞 E) (ha : w930419 E L' w597002 a) :
    w930419 K L m (Algebra.intNorm (𝓞 K) (𝓞 E) a) := by
  obtain ⟨ha0, w350689, w702062⟩ := ha
  refine ⟨Algebra.intNorm_ne_zero.mpr ha0, w228202 m (w681542 w350689), ?_⟩
  intro v _
  have hx : ((a : E)) ≠ 0 := by
    intro h0
    exact ha0 (RingOfIntegers.coe_eq_zero_iff.mp h0)
  have hpos : ∀ w : InfinitePlace E, ∀ hw : w.IsReal, 0 < embedding_of_isReal hw (a : E) := by
    intro w hw
    obtain ⟨w', hw'⟩ := InfinitePlace.comap_surjective (k := E) (K := L') w
    refine w702062 ⟨w, hw⟩ ?_
    simp only [w685162, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨w', hw', hcx w'⟩
  have key := w252781 hx hpos v.1 v.2
  have hc : ((Algebra.intNorm (𝓞 K) (𝓞 E) a : 𝓞 K) : K) = Algebra.norm K (a : E) :=
    Algebra.algebraMap_intNorm (K := K) (L := E) a
  rw [hc]
  exact key

private theorem w150677 {K E L L' : Type} [Field K] [NumberField K] [Field E]
    [NumberField E] [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra K E]
    [Algebra E L'] [Algebra K L'] [Algebra K L] [Algebra L L'] [IsScalarTower K E L']
    [IsScalarTower K L L'] (m : Ideal (𝓞 K)) (w597002 : Ideal (𝓞 E))
    (w681542 : w597002 ≤ m.map (algebraMap (𝓞 K) (𝓞 E))) (A : Ideal (𝓞 L'))
    (hA : IsCoprime A (w597002.map (algebraMap (𝓞 E) (𝓞 L')))) :
    IsCoprime (Ideal.relNorm (𝓞 L) A) (m.map (algebraMap (𝓞 K) (𝓞 L))) := by
  have hle : w597002.map (algebraMap (𝓞 E) (𝓞 L')) ≤ m.map (algebraMap (𝓞 K) (𝓞 L')) := by
    calc w597002.map (algebraMap (𝓞 E) (𝓞 L'))
        ≤ (m.map (algebraMap (𝓞 K) (𝓞 E))).map (algebraMap (𝓞 E) (𝓞 L')) := Ideal.map_mono w681542
      _ = m.map (algebraMap (𝓞 K) (𝓞 L')) := by
        rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  have w874352 : m.map (algebraMap (𝓞 K) (𝓞 L')) =
      (m.map (algebraMap (𝓞 K) (𝓞 L))).map (algebraMap (𝓞 L) (𝓞 L')) := by
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  have hA' : IsCoprime A (m.map (algebraMap (𝓞 K) (𝓞 L'))) := by
    rw [Ideal.isCoprime_iff_sup_eq] at hA ⊢
    exact eq_top_iff.mpr (hA.symm.le.trans (sup_le_sup_left hle A))
  obtain ⟨x, hx, y, hy, hxy⟩ := Ideal.isCoprime_iff_exists.mp hA'
  have hx1 : x - 1 ∈ (m.map (algebraMap (𝓞 K) (𝓞 L))).map (algebraMap (𝓞 L) (𝓞 L')) := by
    rw [← w874352]
    have : x - 1 = -y := by rw [← hxy]; ring
    rw [this]
    exact neg_mem hy
  have hN := w228202 (m.map (algebraMap (𝓞 K) (𝓞 L))) hx1
  refine Ideal.isCoprime_iff_exists.mpr
    ⟨Algebra.intNorm (𝓞 L) (𝓞 L') x, Ideal.intNorm_mem_spanNorm (𝓞 L) hx,
      1 - Algebra.intNorm (𝓞 L) (𝓞 L') x, ?_, by ring⟩
  have := neg_mem hN
  rwa [neg_sub] at this

theorem w412990 {K E L L' : Type} [Field K] [NumberField K] [Field E] [NumberField E]
    [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra K E] [Algebra E L']
    [Algebra K L'] [Algebra K L] [Algebra L L'] [IsScalarTower K E L'] [IsScalarTower K L L']
    [IsGalois K L] [IsGalois E L'] (hcx : ∀ w : InfinitePlace L', w.IsComplex)
    (m : Ideal (𝓞 K)) {w597002 : Ideal (𝓞 E)} (w681542 : w597002 ≤ m.map (algebraMap (𝓞 K) (𝓞 E)))
    {I J : Ideal (𝓞 E)} (h : w139705 E L' w597002 I J) :
    w139705 K L m (Ideal.relNorm (𝓞 K) I) (Ideal.relNorm (𝓞 K) J) := by
  obtain ⟨a, b, A, B, ha, hb, hA, hB, w539986, hBc, heq⟩ := h
  refine ⟨Algebra.intNorm (𝓞 K) (𝓞 E) a, Algebra.intNorm (𝓞 K) (𝓞 E) b,
    Ideal.relNorm (𝓞 L) A, Ideal.relNorm (𝓞 L) B,
    w994848 hcx m w597002 w681542 a ha, w994848 hcx m w597002 w681542 b hb,
    (Ideal.relNorm_eq_bot_iff).not.mpr hA, (Ideal.relNorm_eq_bot_iff).not.mpr hB,
    w150677 m w597002 w681542 A w539986, w150677 m w597002 w681542 B hBc, ?_⟩
  have h2 := congrArg (Ideal.relNorm (𝓞 K)) heq
  simp only [map_mul, Ideal.relNorm_singleton] at h2
  rw [Ideal.relNorm_relNorm (𝓞 K) (𝓞 E) A, Ideal.relNorm_relNorm (𝓞 K) (𝓞 E) B] at h2
  rw [Ideal.relNorm_relNorm (𝓞 K) (𝓞 L) A, Ideal.relNorm_relNorm (𝓞 K) (𝓞 L) B]
  exact h2

end

end w507089

end v648205
