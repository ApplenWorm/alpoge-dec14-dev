import P.M48572

noncomputable section

namespace w439130.w824234

open MvPolynomial V.w052580 V.w618655 w906534 w700125

theorem w954971 : w700125 := by
  intro hC hB w742565 hE
  obtain ⟨E, w131366, w845739⟩ := w742565.enumerate
  obtain ⟨t, htc, w082701⟩ := hE.w592268 (β := v107705)
  have hn : Computable fun q : (ℕ × ℕ) × ℕ => 2 ^ q.2 * q.2 + q.1.2 + 1 :=
    w823596.w686899.add (w823596.w686899.add (w823596.w686899.mul (w823596.w686899.pow (Computable.const 2) Computable.snd) Computable.snd)
      (Computable.snd.comp Computable.fst)) (Computable.const 1)
  refine ⟨fun q => t (E (2 ^ q.2 * q.2 + q.1.2 + 1), q.1.1),
    htc.comp ((w131366.comp hn).pair (Computable.fst.comp Computable.fst)), ?_⟩
  intro s N T x hT hD
  by_cases hnd : T.Nodup
  swap
  · exact Or.inl (w794808 s x hnd)
  have hF : ∀ i, i < N → ∃ F : MvPolynomial (Fin (T.length + 1)) ℤ, F ≠ 0 ∧ v992012 s F ∧
      aeval ((fun o => o.elim (x i) fun l => x (T.get l)) ∘ _root_.finSuccEquiv T.length) F = 0 := by
    intro i hi
    obtain ⟨F, h0, hb, hz⟩ := hD (i :: T) rfl fun j hj => by
      rcases List.mem_cons.1 hj with rfl | hj
      exacts [hi, hT j hj]
    exact ⟨F, h0, hb, by rw [← w668848]; exact hz⟩
  choose! F hF0 w172889 w164261 using hF
  have hPb : ∀ i < N, w596923 s (optionEquivLeft ℤ (Fin T.length) (rename (_root_.finSuccEquiv T.length) (F i))) :=
    fun i hi => w439607 hB (w903527 hB (w172889 i hi) _)
  have hP0 : ∀ i < N, optionEquivLeft ℤ (Fin T.length) (rename (_root_.finSuccEquiv T.length) (F i)) ≠ 0 := by
    intro i hi h
    apply hF0 i hi
    have h1 := (optionEquivLeft ℤ (Fin T.length)).injective (h.trans (map_zero _).symm)
    exact rename_injective _ (Equiv.injective _) (h1.trans (map_zero _).symm)
  have w432456 : ∀ i < N, ((optionEquivLeft ℤ (Fin T.length) (rename (_root_.finSuccEquiv T.length) (F i))).map
      (aeval fun l => x (T.get l)).toRingHom).eval (x i) = 0 := fun i hi => by
    rw [← w667719, aeval_rename]
    exact w164261 i hi
  by_cases w264725 : ∀ i < N, aeval (fun l => x (T.get l))
      (optionEquivLeft ℤ (Fin T.length) (rename (_root_.finSuccEquiv T.length) (F i))).leadingCoeff ≠ 0
  swap
  · simp only [not_forall, not_not, exists_prop] at w264725
    obtain ⟨i, hi, hz⟩ := w264725
    exact Or.inl ⟨_, Polynomial.leadingCoeff_ne_zero.2 (hP0 i hi),
      w586498 hB ((Nat.le_add_left s (s * s)).trans (Nat.le_succ _)) ((hPb i hi).2 _), hz⟩
  refine Or.inr ⟨hnd, ?_⟩
  have hp0 : ∀ i < N, ((optionEquivLeft ℤ (Fin T.length) (rename (_root_.finSuccEquiv T.length) (F i))).map
      (aeval fun l => x (T.get l)).toRingHom) ≠ 0 := fun i hi h => w264725 i hi (by
    have h1 := Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero (aeval fun l => x (T.get l)).toRingHom (w264725 i hi)
    rw [h, Polynomial.leadingCoeff_zero] at h1
    exact h1.symm)
  have w195095 : ∀ i, i < N → ∃ c ∈ E (2 ^ s * s + T.length + 1), w157996 c (x i) (v918387 T x) := by
    intro i hi
    obtain ⟨k, hk, w532320, w578897⟩ := w400622 (hp0 i hi) (w432456 i hi)
    have w099518 : k ≤ s := by
      have := (Polynomial.natDegree_map_le (f := (aeval fun l => x (T.get l)).toRingHom)).trans (hPb i hi).1
      omega
    have hH : v992012 (2 ^ s * s + T.length + 1) (rename (_root_.finSuccEquiv T.length).symm
        ((pderiv none)^[k] (rename (_root_.finSuccEquiv T.length) (F i)))) :=
      w586498 hB ((Nat.mul_le_mul_right s (Nat.pow_le_pow_right (by norm_num) w099518)).trans
        ((Nat.le_add_right _ _).trans (Nat.le_succ _)))
        (w903527 hB (w313189 hB none k (w903527 hB (w172889 i hi) _)) _)
    obtain ⟨c, w613851, w144612⟩ := w845739 _ (T.length + 1) (Nat.add_le_add_right (Nat.le_add_left _ _) 1) _ hH
    have h0 : ∀ H : MvPolynomial (Fin (T.length + 1)) ℤ,
        pderiv 0 (rename Fin.val H) = rename Fin.val (pderiv 0 H) := fun H => by
      simpa using pderiv_rename Fin.val_injective (0 : Fin (T.length + 1)) H
    have w918091 : ∀ D : MvPolynomial (Option (Fin T.length)) ℤ,
        pderiv 0 (rename (_root_.finSuccEquiv T.length).symm D) =
          rename (_root_.finSuccEquiv T.length).symm (pderiv none D) := fun D => by
      simpa using pderiv_rename (_root_.finSuccEquiv T.length).symm.injective none D
    refine ⟨c, w613851, ?_, ?_⟩
    · rw [w748205 hC, w144612, aeval_rename, aeval_rename, w533155, w667719,
        w191546, ← Polynomial.iterate_derivative_map]
      exact w532320
    · rw [w748205 hC, w419443 hC, w144612, h0, aeval_rename, w918091, aeval_rename, w533155, w667719,
        ← Function.iterate_succ_apply' (pderiv none), w191546,
        ← Polynomial.iterate_derivative_map]
      exact w578897
  choose! cd w893140 hcd using w195095
  refine ⟨List.ofFn fun j : Fin N => cd j, (w082701 _ _ _).2 ⟨List.length_ofFn, fun b hb => ?_⟩,
    fun i hi => Or.inr ?_⟩
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hb
    exact w893140 j j.isLt
  · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_ofFn]
    exact hcd i hi

end w439130.w824234
