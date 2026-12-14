import Mathlib
import P.M33870
import P.M96595
import P.M68724
import P.M46765
import P.M88849

namespace v648205

namespace w507089

open NumberField NumberField.InfinitePlace

noncomputable section

theorem w059555 (h₁ : w603684) {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] (hc : IsCyclic Gal(L/K)) (m : Ideal (𝓞 K))
    (hm : m ≠ ⊥) :
    Subgroup.closure {g : Gal(L/K) | ∃ p : Ideal (𝓞 K), p.IsMaximal ∧ ¬ w988379 K L p ∧
      IsCoprime p m ∧ v254319 K L p = g} = ⊤ := by
  classical
  have hab : ∀ a b : Gal(L/K), a * b = b * a := by
    let _ := IsCyclic.commGroup (α := Gal(L/K))
    exact fun a b => mul_comm a b
  set G' := Subgroup.closure {g : Gal(L/K) | ∃ p : Ideal (𝓞 K), p.IsMaximal ∧ ¬ w988379 K L p ∧
      IsCoprime p m ∧ v254319 K L p = g} with hG'
  by_contra w713276
  have hnorm : G'.Normal := ⟨fun n hn g => by rw [hab g n, mul_inv_cancel_right]; exact hn⟩
  set F := IntermediateField.fixedField G' with hF
  have hcF : IsCyclic Gal(F/K) :=
    isCyclic_of_surjective (AlgEquiv.restrictNormalHom F)
      (AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := F) L)
  have w147749 : 1 < Module.finrank K F := by
    have hpos : 0 < Module.finrank K F := Module.finrank_pos
    have hne1 : Module.finrank K F ≠ 1 := by
      intro h1
      rw [IntermediateField.finrank_eq_one_iff] at h1
      apply w713276
      rw [← IntermediateField.fixingSubgroup_fixedField G', ← hF, h1,
        IntermediateField.fixingSubgroup_bot]
    omega
  obtain ⟨w296986, w898044, w666115, -⟩ := h₁ K L hc
  obtain ⟨w138701, w952247, w858295, w519104⟩ := h₁ K F hcF
  set m' := w138701 * w296986 * m with hm'
  have w227465 : m' ≠ ⊥ := by
    simp only [hm', ne_eq, Ideal.mul_eq_bot, not_or]
    exact ⟨⟨w952247, w898044⟩, hm⟩
  have w590685 : m' ≤ w138701 := le_trans Ideal.mul_le_left Ideal.mul_le_left
  have hfin := w519104 m' w227465 w590685
  have w099379 : ∀ a b : Gal(F/K), a * b = b * a := by
    let _ := IsCyclic.commGroup (α := Gal(F/K))
    exact fun a b => mul_comm a b
  have w399561 : w618426 K F m' ≤ 1 := by
    apply w572372
    intro p hp w527694
    have w217345 := w527694
    rw [hm', IsCoprime.mul_right_iff, IsCoprime.mul_right_iff] at w217345
    obtain ⟨⟨w675870, hpL⟩, w136866⟩ := w217345
    have key : ∀ I : Ideal (𝓞 K), IsCoprime p I → ¬ I ≤ p := by
      intro I h hI
      rw [Ideal.isCoprime_iff_sup_eq, sup_eq_left.mpr hI] at h
      exact hp.ne_top h
    have w123843 : ¬ w988379 K L p := fun h => key _ hpL ((w666115 p hp).mpr h)
    have w538314 : ¬ w988379 K F p := fun h => key _ w675870 ((w858295 p hp).mpr h)
    have hmem : v254319 K L p ∈ G' := Subgroup.subset_closure ⟨p, hp, w123843, w136866, rfl⟩
    obtain ⟨Q, w703124, w000446⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) p
    have hQp : Q.under (𝓞 K) = p := w000446.over.symm
    have hσ := w015166 hab hp w123843 Q hQp
    have hres := w923181 (F := F) Q _ hσ
    have h1 : (v254319 K L p).restrictNormal F = 1 := by
      ext x
      rw [AlgEquiv.one_apply]
      have hc1 := AlgEquiv.restrictNormal_commutes (v254319 K L p) F x
      change (((v254319 K L p).restrictNormal F x : F) : L) = (x : L)
      change algebraMap F L ((v254319 K L p).restrictNormal F x) = _
      rw [hc1]
      exact (IntermediateField.mem_fixedField_iff G' _).mp x.2 _ hmem
    rw [h1] at hres
    have : (Q.under (𝓞 F)).IsMaximal := by infer_instance
    have hQF : (Q.under (𝓞 F)).under (𝓞 K) = p := by rw [Ideal.under_under, hQp]
    have w369937 : v254319 K F p = 1 := by
      have h2 := w135951 w099379 (Q.under (𝓞 F))
        (w715210 w538314 _ hQF) 1 hres
      rwa [hQF] at h2
    obtain ⟨P, w044968, hPp, w773064⟩ := w889021 w099379 hp w538314 w369937
    refine ⟨P, Ring.ne_bot_of_isMaximal_of_not_isField w044968 (RingOfIntegers.not_isField F), ?_, w773064⟩
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra hc'
    have hle : m'.map (algebraMap (𝓞 K) (𝓞 F)) ≤ P :=
      calc m'.map (algebraMap (𝓞 K) (𝓞 F)) ≤ P ⊔ m'.map (algebraMap (𝓞 K) (𝓞 F)) := le_sup_right
        _ = P := (w044968.eq_of_le hc' le_sup_left).symm
    rw [Ideal.map_le_iff_le_comap] at hle
    apply key m' w527694
    rw [← hPp]
    exact hle
  omega

end

end w507089

end v648205
