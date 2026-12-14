import Mathlib
import P.M33870
import P.M20871
import P.M96595
import P.M51919
import P.M63431
import P.M30759
import P.M51364
import P.M33095
import P.M74590
import P.M28751
import P.M45720

namespace v648205.w538264.w107924

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem w647300 {n : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (p : Ideal (𝓞 K)) (hp : p.IsMaximal) (k : ℕ)
    (hk : w507089.w836705.v490912 K (Ideal.span {(n : 𝓞 K)}) p < k) :
    (w223195 K n ⊔ w507089.w836705.w186004 K p k).index ≠ 0 ∧
      (w223195 K n ⊔ w507089.w836705.w186004 K p k).index ≤
        n ^ 2 * Ideal.absNorm p ^ w507089.w836705.v490912 K (Ideal.span {(n : 𝓞 K)}) p := by
  classical
  have : p.IsPrime := hp.isPrime
  have w634210 : w507089.w836705.w186004 K p k ≤ w507089.w836705.w186004 K p 0 :=
    w507089.w836705.w036480 p (Nat.zero_le k)
  have hz : IsPrimitiveRoot (⟨ζ, hζ.isIntegral hn⟩ : 𝓞 K) n :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap (𝓞 K) K) hζ
      RingOfIntegers.coe_injective
  obtain ⟨g, hg⟩ := w568910.w836323 p hp
  obtain ⟨f, hf⟩ := w568910.w280025 p hp k
  have hpk : p ^ k ≠ ⊥ :=
    pow_ne_zero _ (Ideal.bot_lt_of_maximal p (RingOfIntegers.not_isField K)).ne'
  have : Finite (𝓞 K ⧸ p ^ k) := Ideal.finiteQuotientOfFreeOfNeBot _ hpk
  have : Finite (𝓞 K ⧸ p ^ k)ˣ := inferInstance
  obtain ⟨h1, h2⟩ := w568910.w162169 n f _ hf
  have h3 := w568910.v082852 hn hz p hp k hk.le
  obtain ⟨h4, h5⟩ := w568910.w390380 hn g _ _ hg w634210 h1
  refine ⟨h4, h5.trans ?_⟩
  calc n * ((powMonoidHom n : _ →* _).range ⊔
          (w507089.w836705.w186004 K p k).subgroupOf (w507089.w836705.w186004 K p 0)).index
      ≤ n * (n * Ideal.absNorm p ^ w507089.w836705.v490912 K (Ideal.span {(n : 𝓞 K)}) p) :=
        Nat.mul_le_mul_left _ (h2.trans h3)
    _ = _ := by ring

end

end v648205.w538264.w107924
