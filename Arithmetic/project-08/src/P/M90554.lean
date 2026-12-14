import P.M65371

noncomputable section

namespace w439130.w285463

open w705092

theorem w548450 : w308957 := by
  intro standard w558289 parts w683356 w199792 k K _ _ _ _ w313416 w653367 Q hQ w653489
  classical
  obtain ⟨u, hu⟩ : ∃ u : K, u ∉ Q := by
    by_contra hc
    push Not at hc
    exact w653489 (eq_top_iff.mpr fun x _ => hc x)
  have hu0 : u ≠ 0 := fun h0 => hu (h0 ▸ Q.zero_mem)
  have w351318 : u⁻¹ ∈ Q := (Q.mem_or_inv_mem u).resolve_left hu
  have w208364 : Transcendental k u⁻¹ := by
    intro halg
    exact hu (((w683356 k K w313416).2.1 u).mpr (IsAlgebraic.inv_iff.mp halg) Q hQ)
  obtain ⟨hcov, hsub, hsup, -, -⟩ := standard k K w313416 u⁻¹ w208364
  set t : K := u⁻¹ with ht
  set A := v911682 k t with hA
  set B := v911682 k t⁻¹ with hB
  have w769255 : (A : Set K) ⊆ Q := (hsub Q hQ).mpr w351318
  have w776756 := hcov.1
  have w375812 : IsDedekindDomain A.toSubring := w776756.w535623
  have w257526 : IsFractionRing A.toSubring K := w776756.fraction
  have w674138 : FiniteDimensional k (H A B) := (w199792 k K w313416 w653367 t w208364).1
  have w374571 : ∀ j : ℕ, ∃ f : K, f - u ^ (j + 1) ∈ Q ∧
      ∀ W : ValuationSubring K, W ≠ Q → (A : Set K) ⊆ W → f ∈ W := by
    intro j
    obtain ⟨f, hf1, hf2⟩ := parts K A.toSubring w375812 w257526 {Q} (fun _ => u ^ (j + 1)) 1
      (by intro P hP; rw [Finset.mem_singleton] at hP; subst hP; exact w769255)
    refine ⟨f, by simpa using hf1 Q (Finset.mem_singleton_self Q), fun W hW w456188 => ?_⟩
    exact hf2 W (by simpa using hW) w456188
  choose f w606310 w784762 using w374571
  have w182859 : ∀ W : ValuationSubring K, (A : Set K) ⊆ W → Over k W :=
    fun W hW c => hW (A.algebraMap_mem c)
  have hmem : ∀ j : ℕ, f j ∈ A ⊔ B := by
    intro j
    refine (hsup (f j)).mpr ⟨j + 1, ?_⟩
    have := (w558289 K A.toSubring w375812 w257526).1 A.toSubring le_rfl (t ^ (j + 1) * f j) ?_
    · exact this
    intro W hW
    by_cases w447747 : W = Q
    · subst w447747
      have h1 : t ^ (j + 1) * f j = t ^ (j + 1) * (f j - u ^ (j + 1)) + 1 := by
        rw [ht, mul_sub, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hu0)]; ring
      rw [h1]
      exact W.add_mem _ _ (W.mul_mem _ _ (W.pow_mem w351318 _) (w606310 j)) W.one_mem
    · have w475758 : t ∈ W := (hsub W (w182859 W hW)).mp hW
      exact W.mul_mem _ _ (W.pow_mem w475758 _) (w784762 j W w447747 hW)
  let v : Fin (Module.finrank k (H A B) + 1) → H A B := fun i =>
    Submodule.Quotient.mk ⟨f i, hmem i⟩
  have w578199 : ¬ LinearIndependent k v := by
    intro hli
    have := hli.fintype_card_le_finrank
    simp at this
  obtain ⟨g, hg0, i0, w802658⟩ := Fintype.not_linearIndependent_iff.mp w578199
  set s : K := ∑ i, g i • f i with hs
  have hsN : s ∈ A.toSubmodule ⊔ B.toSubmodule := by
    have hq : Submodule.Quotient.mk (p := (A.toSubmodule ⊔ B.toSubmodule).submoduleOf
        (A ⊔ B).toSubmodule) (∑ i, g i • (⟨f i, hmem i⟩ : (A ⊔ B).toSubmodule)) = 0 := by
      rw [← Submodule.mkQ_apply, map_sum, ← hg0]
      simp only [map_smul, Submodule.mkQ_apply, v]
    have := (Submodule.Quotient.mk_eq_zero _).mp hq
    change ((∑ i, g i • (⟨f i, hmem i⟩ : (A ⊔ B).toSubmodule) : (A ⊔ B).toSubmodule) : K) ∈
      A.toSubmodule ⊔ B.toSubmodule at this
    simpa [hs, Submodule.coe_sum] using this
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hsN
  have w772803 : a ∈ A := ha
  have w224255 : b ∈ B := hb
  refine ⟨b, ?_, ?_⟩
  ·
    intro w959584
    have w034466 : s ∈ Q := by rw [← hab]; exact Q.add_mem _ _ (w769255 w772803) w959584
    have hdiff : s - ∑ i, g i • u ^ ((i : ℕ) + 1) ∈ Q := by
      rw [hs, ← Finset.sum_sub_distrib]
      refine Q.sum_mem fun i _ => ?_
      rw [← smul_sub, Algebra.smul_def]
      exact Q.mul_mem _ _ (hQ _) (w606310 i)
    have hpQ : ∑ i, g i • u ^ ((i : ℕ) + 1) ∈ Q := by
      have := sub_mem w034466 hdiff
      simpa using this
    have w713276 : (Finset.univ.filter fun i => g i ≠ 0).Nonempty := ⟨i0, by simp [w802658]⟩
    set m := (Finset.univ.filter fun i => g i ≠ 0).max' w713276 with hm
    have w211676 : g m ≠ 0 := by
      have := (Finset.univ.filter fun i => g i ≠ 0).max'_mem w713276
      simpa [hm] using this
    have hvu : 1 < Q.valuation u := by
      rw [← not_le, Q.valuation_le_one_iff]; exact hu
    have hvc : ∀ c : k, c ≠ 0 → Q.valuation (algebraMap k K c) = 1 := by
      intro c hc
      have hx : algebraMap k K c ≠ 0 := by simpa using hc
      apply le_antisymm ((Q.valuation_le_one_iff _).mpr (hQ c))
      have h2 := (Q.valuation_le_one_iff _).mpr (hQ c⁻¹)
      rw [map_inv₀, map_inv₀] at h2
      exact (inv_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hx))).mp h2
    have w220495 : ∀ i, g i ≠ 0 →
        Q.valuation (g i • u ^ ((i : ℕ) + 1)) = Q.valuation u ^ ((i : ℕ) + 1) := by
      intro i hi
      rw [Algebra.smul_def, map_mul, hvc _ hi, one_mul, map_pow]
    have w961853 : Q.valuation u ≠ 0 := (Valuation.ne_zero_iff _).mpr hu0
    have hsum := Valuation.map_sum_eq_of_lt (v := Q.valuation) (s := Finset.univ)
      (f := fun i => g i • u ^ ((i : ℕ) + 1)) (Finset.mem_univ m) (by
        intro i hi
        have w588651 : i ≠ m := by simpa using hi
        rw [w220495 m w211676]
        by_cases hgi : g i = 0
        · rw [hgi, zero_smul, map_zero]
          exact zero_lt_iff.mpr (pow_ne_zero _ w961853)
        · rw [w220495 i hgi]
          have hle : i ≤ m := Finset.le_max' _ i (by simp [hgi])
          have hlt : (i : ℕ) < m := lt_of_le_of_ne hle (fun h => w588651 (Fin.ext h))
          exact pow_lt_pow_right₀ hvu (by omega))
    have := (Q.valuation_le_one_iff _).mpr hpQ
    rw [hsum] at this
    rw [w220495 m w211676] at this
    exact absurd this (not_le.mpr (one_lt_pow₀ hvu (by omega)))
  · intro Q' hQ' w960237
    rcases hcov.2.2 Q' w960237 with hA' | hB'
    · have hs' : s ∈ Q' := by
        rw [hs]
        refine Q'.sum_mem fun i _ => ?_
        rw [Algebra.smul_def]
        exact Q'.mul_mem _ _ (w960237 _) (w784762 i Q' hQ' hA')
      have : b = s - a := by rw [← hab]; ring
      rw [this]
      exact sub_mem hs' (hA' w772803)
    · exact hB' w224255

end w439130.w285463
