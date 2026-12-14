import Mathlib
import P.M33870
import P.M20871
import P.M71685
import P.M96595
import P.M46765
import P.M27635
import P.M75715
import P.M33510
import P.M86658
import P.M10642
import P.M10454
import P.M54677

namespace v648205.w538264

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
  [IsGalois K K']

theorem w125151 (hr : w590000) (hab : ∀ a b : Gal(K'/K), a * b = b * a)
    (χ χ' : Gal(K'/K) →* ℂˣ) (a : Ideal (𝓞 K)) (ha : a ≠ ⊥)
    (h : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ a ≤ p →
      (w636409.w043416 hr χ).toFun p = (w636409.w043416 hr χ').toFun p) :
    χ = χ' := by
  classical
  set ψ : Gal(K'/K) →* ℂˣ := χ * χ'⁻¹ with w712321
  have key : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ a ≤ p → ¬ w507089.w988379 K K' p →
      ψ (w507089.v254319 K K' p) = 1 := by
    intro p hp hap w092302
    obtain ⟨Q, w544475, hQl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K') p
    have hQ : Q.under (𝓞 K) = p := hQl.over.symm
    have hσ := w507089.w015166 hab hp w092302 Q hQ
    have w660186 := w507089.w715210 w092302 Q hQ
    have e1 := (hr K K' χ).choose_spec.1 Q (w507089.v254319 K K' p) hσ
    have e2 := (hr K K' χ').choose_spec.1 Q (w507089.v254319 K K' p) hσ
    have hh := h p hp hap
    change (hr K K' χ).choose.toFun p = (hr K K' χ').choose.toFun p at hh
    rw [hQ] at e1 e2
    rw [e1, e2] at hh
    have triv : ∀ φ : Gal(K'/K) →* ℂˣ, ∀ g ∈ Q.inertia Gal(K'/K), φ g = 1 := by
      intro φ g hg
      rw [w660186] at hg
      rw [Subgroup.mem_bot.mp hg, map_one]
    rw [ite_eq_left_iff.mpr fun hn => absurd (triv χ) hn,
      ite_eq_left_iff.mpr fun hn => absurd (triv χ') hn] at hh
    have hχ : χ (w507089.v254319 K K' p) = χ' (w507089.v254319 K K' p) := Units.ext hh
    rw [w712321, MonoidHom.mul_apply, MonoidHom.inv_apply, hχ, mul_inv_cancel]
  set S := (w636409.w194953 (K := K) (L := K')).toFinset with hS
  set m : Ideal (𝓞 K) := a * ∏ v ∈ S, v.asIdeal with w358442
  have hm : m ≠ ⊥ := by
    rw [w358442, Ne, Ideal.mul_eq_bot, not_or]
    refine ⟨ha, ?_⟩
    rw [← Submodule.zero_eq_bot]
    exact Finset.prod_ne_zero_iff.mpr fun v _ => by rw [Submodule.zero_eq_bot]; exact v.ne_bot
  have good : ∀ p : Ideal (𝓞 K), p.IsMaximal → IsCoprime p m →
      ¬ a ≤ p ∧ ¬ w507089.w988379 K K' p := by
    intro p hp hcop
    rw [Ideal.isCoprime_iff_sup_eq] at hcop
    have hmp : ¬ m ≤ p := by
      intro hle
      rw [sup_eq_left.mpr hle] at hcop
      exact hp.ne_top hcop
    refine ⟨fun hap => hmp (le_trans Ideal.mul_le_left hap), fun w092302 => hmp ?_⟩
    have hpb : p ≠ ⊥ := Ideal.IsMaximal.ne_bot_of_isIntegral_int p
    let v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) := ⟨p, hp.isPrime, hpb⟩
    have w573381 : v ∈ S := by
      rw [hS, Set.Finite.mem_toFinset]
      intro Q w544475 hQ
      have := w544475
      change Q.under (𝓞 K) = p at hQ
      have hr' := w092302
      rw [← hQ] at hr'
      exact (w507089.v900284.w435617 Q).mp hr'
    refine le_trans Ideal.mul_le_right (le_trans Ideal.prod_le_inf ?_)
    exact Finset.inf_le (f := fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) => v.asIdeal) w573381
  have hc : IsCyclic Gal(↥(w507089.v900284.w599111 ψ)/K) :=
    w507089.w154471 _ (w507089.v900284.w145345 ψ)
  have w005232 := w507089.w059555 w507089.w276177 hc m hm
  have w441061 : ∀ g : Gal(↥(w507089.v900284.w599111 ψ)/K), w507089.v900284.w612681 ψ g = 1 := by
    intro g
    have hg : g ∈ Subgroup.closure {g : Gal(↥(w507089.v900284.w599111 ψ)/K) | ∃ p : Ideal (𝓞 K),
        p.IsMaximal ∧ ¬ w507089.w988379 K (w507089.v900284.w599111 ψ) p ∧ IsCoprime p m ∧
        w507089.v254319 K (w507089.v900284.w599111 ψ) p = g} := by
      rw [w005232]; exact Subgroup.mem_top g
    have hle : Subgroup.closure {g : Gal(↥(w507089.v900284.w599111 ψ)/K) | ∃ p : Ideal (𝓞 K),
        p.IsMaximal ∧ ¬ w507089.w988379 K (w507089.v900284.w599111 ψ) p ∧ IsCoprime p m ∧
        w507089.v254319 K (w507089.v900284.w599111 ψ) p = g} ≤ (w507089.v900284.w612681 ψ).ker := by
      rw [Subgroup.closure_le]
      rintro _ ⟨p, hp, w858295, hcop, rfl⟩
      obtain ⟨hap, w092302⟩ := good p hp hcop
      obtain ⟨Q, w544475, hQl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K') p
      have hQ : Q.under (𝓞 K) = p := hQl.over.symm
      have hσ := w507089.w015166 hab hp w092302 Q hQ
      have hτ := w507089.v900284.w694091 (w507089.v900284.w599111 ψ) hσ
      have hQF : (Q.under (𝓞 (w507089.v900284.w599111 ψ))).under (𝓞 K) = p := by
        rw [Ideal.under_under]; exact hQ
      rw [← hQF] at w858295
      have e := w507089.v900284.w702693 (w507089.v900284.w612681 ψ) w858295 hτ
      rw [hQF] at e
      rw [SetLike.mem_coe, MonoidHom.mem_ker, e, w507089.v900284.w614903]
      exact key p hp hap w092302
    exact hle hg
  have hψ : ψ = 1 := by
    ext1 σ
    rw [MonoidHom.one_apply, ← w507089.v900284.w614903 ψ σ]
    exact w441061 _
  ext1 σ
  have := DFunLike.congr_fun hψ σ
  rw [w712321, MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.one_apply] at this
  exact mul_inv_eq_one.mp this

end

end v648205.w538264
