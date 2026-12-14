import P.M38758
import P.M86485

noncomputable section

open Module Filter IntermediateField
open scoped LaurentSeries

namespace w439130.w705092.Field

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem w609286 {P : ValuationSubring K} (hP : ∀ a, algebraMap k K a ∈ P) {z : K} (hz : z ∉ P) {m : ℕ}
    (c : Fin m → k) (h : ∑ i, c i • z ^ (i.1 + 1) ∈ P) : c = 0 := by
  induction m with
  | zero => exact Subsingleton.elim _ _
  | succ m ih =>
    have h0 : z ≠ 0 := fun h => hz (h ▸ P.zero_mem)
    have e : ∑ i, c i • z ^ (i.1 + 1) = z * (algebraMap k K (c 0) + ∑ i : Fin m, c i.succ • z ^ (i.1 + 1)) := by
      simp only [Fin.sum_univ_succ, Algebra.smul_def, mul_add, Finset.mul_sum, Fin.val_zero, Fin.val_succ]
      exact congrArg₂ _ (by ring) (Finset.sum_congr rfl fun _ _ => by ring)
    have h1 := mul_mem ((P.mem_or_inv_mem z).resolve_left hz) h
    rw [e, inv_mul_cancel_left₀ h0] at h1
    have h2 := congrFun (ih (fun i => c i.succ) (by simpa using sub_mem h1 (hP (c 0))))
    refine funext (Fin.cases (by_contra fun hc => hz ?_) h2)
    simp only [e, show ∀ i : Fin m, c i.succ = 0 from h2, zero_smul, Finset.sum_const_zero, add_zero] at h
    simpa [show c 0 ≠ 0 from hc] using mul_mem h (hP (c 0)⁻¹)

theorem w577503 : w503582 := by
  intro cl pl k K _ _ _ _ g j hg ⟨t, ht⟩
  by_contra! hno
  have w592256 (y : K) (hy : (j y).order ≠ 0) := hg.2 y fun ⟨a, ha⟩ => hy (ha ▸ w233286 j a)
  obtain ⟨h1, h2, -⟩ := w592256 t (by omega)
  obtain ⟨h0, _, h3⟩ := w592256 t⁻¹ (by rw [w205033]; omega)
  rw [show k⟮t⁻¹⟯ = k⟮t⟯ from le_antisymm (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self k t)))
    (adjoin_simple_le_iff.2 (inv_mem_iff.1 (mem_adjoin_simple_self k t⁻¹)))] at h3
  obtain ⟨m, hm, hgm⟩ := (h3.and (eventually_gt_atTop g)).exists
  obtain ⟨z, hz, hzt, w138866⟩ := w606177 cl j h1 ht
  obtain ⟨W, _, hW, w638893⟩ := w692841 h1 m
  obtain ⟨Q, hQ⟩ := w548217 j
  have hL := (cl k K t⁻¹ h0 ‹_›).2.2.2.1 m
  rw [inv_inv] at hL
  simp only [inv_pow, div_inv_eq_mul] at hL
  have hn : m ≤ m * finrank k⟮t⟯ K := Nat.le_mul_of_pos_right _ finrank_pos
  have : FiniteDimensional k (w146028 k t⁻¹ m) := .of_finrank_pos (by omega)
  have it : IsIntegral (Algebra.adjoin k {t}) t :=
    isIntegral_algebraMap (x := (⟨t, Algebra.self_mem_adjoin_singleton k t⟩ : Algebra.adjoin k {t}))
  let R := (integralClosure (Algebra.adjoin k {t}) K).toSubmodule.restrictScalars k
  let T := R.mkQ ∘ₗ (w146028 k t⁻¹ m).subtype.coprod (Fintype.linearCombination k fun i : Fin m => z ^ (i.1 + 1))
  have hr : LinearMap.range T ≤ W.map R.mkQ := by
    rintro _ ⟨⟨f, c⟩, rfl⟩
    obtain ⟨w, hw, h⟩ := w638893 (f.1 + ∑ i, c i • z ^ (i.1 + 1)) (by
      rw [add_mul, Finset.sum_mul]
      refine ((hL _).1 f.2).2.add (IsIntegral.sum _ fun i _ => ?_)
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt i.2
      rw [smul_mul_assoc, show z ^ (i.1 + 1) * t ^ m = (z * t) ^ (i.1 + 1) * t ^ d by
        rw [congrArg (t ^ ·) hd]; ring]
      exact R.smul_mem _ ((hzt.pow _).mul (it.pow _)))
    exact ⟨w, hw, ((Submodule.Quotient.eq _).2 h).symm⟩
  have hk : LinearMap.ker T ≤ k ∙ (⟨1, (hL 1).2 ⟨isIntegral_one, isIntegral_one.mul (it.pow m)⟩⟩, 0) := by
    rintro ⟨f, c⟩ h
    have h := (w856997 t (f.1 + ∑ i, c i • z ^ (i.1 + 1))).1 ((Submodule.Quotient.mk_eq_zero R).1 h)
    have hf : w096939 j f.1 := fun P hP hy => (P.mem_or_inv_mem t).elim (fun htP => (add_mem_cancel_right
      (sum_mem fun i _ => (Algebra.smul_def (c i) (z ^ (i.1 + 1))).symm ▸ mul_mem (hP _) (pow_mem (w138866 P hP htP hy) _))).1
        (h P hP htP)) ((w856997 _ _).1 ((hL _).1 f.2).1 P hP)
    obtain ⟨a, ha⟩ := w719892 hg (f := f.1) fun P hP => by
      by_cases! hy : ∃ y ∈ P, (j y).order < 0
      exacts [hf P hP hy, (pl k K g j hg ⟨t, ht⟩).2 P hP hy _ (hno _ hf)]
    have hk (a : k) : algebraMap k K a ∈ Q := (hQ _).2 (w233286 j a).ge
    obtain rfl := w609286 hk (z := z) (by rw [hQ]; omega) c
      (by simpa using sub_mem (h Q hk ((hQ _).2 (by omega))) ((hQ _).2 (hno _ hf)))
    exact Submodule.mem_span_singleton.2 ⟨a, Prod.ext (Subtype.ext (by simp [← ha, Algebra.smul_def])) (by simp)⟩
  have e := T.finrank_range_add_finrank_ker
  have h4 := (Submodule.finrank_mono hr).trans (Submodule.finrank_map_le _ _)
  have h5 := (Submodule.finrank_mono hk).trans (finrank_span_le_card _)
  simp only [finrank_prod, finrank_fintype_fun_eq_card, Fintype.card_fin, Set.toFinset_singleton,
    Finset.card_singleton] at e h5
  omega

end w439130.w705092.Field
