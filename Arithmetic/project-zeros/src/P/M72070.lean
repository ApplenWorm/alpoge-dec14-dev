import Mathlib
import P.M40699

namespace v648205

namespace w507089

namespace w836705

namespace v349236

namespace w574699

open NumberField IsDedekindDomain

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]

theorem w359454 {p : Ideal (𝓞 K)} (hp : p.IsMaximal) (hp0 : p ≠ ⊥) :
    ∃ N : ℕ, ∀ (n : ℕ) (w : 𝓞 M),
      (∀ Q : Ideal (𝓞 M), Q.IsMaximal → Q.under (𝓞 K) = p → w ∈ Q ^ (N * n)) →
        w ∈ Ideal.map (algebraMap (𝓞 K) (𝓞 M)) (p ^ n) := by
  classical
  have hinj : Function.Injective (algebraMap (𝓞 K) (𝓞 M)) :=
    FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 M)
  have w632629 : Ideal.map (algebraMap (𝓞 K) (𝓞 M)) p ≠ ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective hinj).not.mpr hp0
  have hfin : (p.primesOver (𝓞 M)).Finite := IsDedekindDomain.primesOver_finite p (𝓞 M)
  have hmem : ∀ Q : Ideal (𝓞 M), Q ∈ hfin.toFinset ↔ Q.IsPrime ∧ Q.LiesOver p := by
    intro Q
    simp [Ideal.primesOver]
  have hmax : ∀ Q ∈ hfin.toFinset, Q.IsMaximal := by
    intro Q hQ
    have hQ' : Q ∈ p.primesOver (𝓞 M) := (Set.Finite.mem_toFinset hfin).mp hQ
    exact hQ'.1.isMaximal (Ideal.ne_bot_of_mem_primesOver hp0 hQ')
  have hIJ : (∏ Q ∈ hfin.toFinset, Q) ≤ (Ideal.map (algebraMap (𝓞 K) (𝓞 M)) p).radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf ?_
    rintro P ⟨hJP, hP⟩
    have hP0 : P ≠ ⊥ := fun h => w632629 (le_bot_iff.mp (h ▸ hJP))
    have hpP : p ≤ P.under (𝓞 K) := Ideal.map_le_iff_le_comap.mp hJP
    have w974735 : p = P.under (𝓞 K) :=
      hp.eq_of_le (Ideal.IsPrime.ne_top (Ideal.IsPrime.under (𝓞 K) P)) hpP
    have hPs : P ∈ hfin.toFinset := (hmem P).mpr ⟨hP, ⟨w974735⟩⟩
    exact Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ hPs)
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hIJ
    (IsNoetherian.noetherian (∏ Q ∈ hfin.toFinset, Q))
  refine ⟨N, fun n w hw => ?_⟩
  have hcop : (hfin.toFinset : Set (Ideal (𝓞 M))).Pairwise
      (Function.onFun IsCoprime fun Q : Ideal (𝓞 M) => Q ^ (N * n)) := by
    intro Q hQ Q' hQ' w713276
    have h1 : IsCoprime Q Q' := Ideal.isCoprime_iff_sup_eq.mpr
      ((hmax Q hQ).coprime_of_ne (hmax Q' hQ') w713276)
    exact h1.pow
  have hw' : w ∈ ∏ Q ∈ hfin.toFinset, Q ^ (N * n) := by
    rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime hcop]
    simp only [Submodule.mem_iInf]
    intro Q hQ
    obtain ⟨-, hQl⟩ := (hmem Q).mp hQ
    exact hw Q (hmax Q hQ) hQl.over.symm
  rw [Finset.prod_pow, pow_mul] at hw'
  rw [Ideal.map_pow]
  exact Ideal.pow_right_mono hN n hw'

end w574699

end v349236

end w836705

end w507089

end v648205
