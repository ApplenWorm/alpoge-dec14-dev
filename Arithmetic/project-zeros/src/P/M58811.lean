import Mathlib
import P.M33870
import P.M20871
import P.M60344
import P.M78780
import P.M24001
import P.M87949
import P.M63840
import P.M18136
import P.M91847
import P.M13969
import P.M46765
import P.M38374
import P.M54508

namespace v648205.w538264

open NumberField NumberField.InfinitePlace Complex

noncomputable section

theorem w689543 {K : Type} [Field K] [NumberField K] (c : w043154 K) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M), w305961 c M := by
  classical
  obtain ⟨n₀, hn₀, hc⟩ := v553956 c
  have hn : 3 ≤ n₀ * 3 := by omega
  obtain ⟨K', _, _, _, _, hab', hK', ζ, hζ⟩ := w845481 K hn
  obtain ⟨c', w245098, hc'⟩ := w323089 hK' c
  have w905019 : ∀ I : Ideal (𝓞 K'), I ≠ ⊥ → IsCoprime I c'.modulus → c'.toFun I ^ (n₀ * 3) = 1 := by
    intro I hI hcop
    have w713276 : c'.toFun I ≠ 0 := fun h0 => ((c'.eq_zero_iff I hI).mp h0) hcop
    have w513829 : Ideal.relNorm (𝓞 K) I ≠ ⊥ := fun h => hI (Ideal.relNorm_eq_bot_iff.mp h)
    have w380577 : IsCoprime (Ideal.relNorm (𝓞 K) I) c.modulus := by
      by_contra hnc
      apply w713276
      rw [hc' I]
      exact (c.eq_zero_iff _ w513829).mpr hnc
    rw [hc' I, pow_mul, hc _ w513829 w380577, one_pow]
  obtain ⟨L, _, _, _, _, hab, ψ, a, ha, hψ⟩ := w382647 hn hζ c' w905019
  have hr : w590000 := v648205.w302545
  have hhk : w632576 := v648205.w931557
  have w763468 : ∀ p : Ideal (𝓞 K'), p.IsMaximal → ¬ a ≤ p →
      c'.toFun p = (w636409.w043416 hr ψ).toFun p := by
    intro p hp hap
    obtain ⟨w092302, w107972⟩ := hψ p hp hap
    obtain ⟨Q, w703124, w000446⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) p
    have hQ : Q.under (𝓞 K') = p := w000446.over.symm
    have w660186 := w507089.w715210 w092302 Q hQ
    have hσ := w507089.w015166 hab hp w092302 Q hQ
    have hd := (hr K' L ψ).choose_spec.1 Q (w507089.v254319 K' L p) hσ
    have w500537 : ∀ g ∈ Q.inertia Gal(L/K'), ψ g = 1 := by
      intro g hg
      rw [w660186, Subgroup.mem_bot] at hg
      rw [hg, map_one]
    rw [if_pos w500537, hQ] at hd
    rw [w107972]
    exact hd.symm
  have w157548 : w305961 c' L :=
    w759860 hhk a ha w763468 (w414495 hab hr hhk ψ)
  exact ⟨L, inferInstance, inferInstance, w506445 hr hhk hab' c c' hc' w157548⟩

end

end v648205.w538264
