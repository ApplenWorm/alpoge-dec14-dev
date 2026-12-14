import P.M26994
import P.M85140

namespace w439130.w902588.w880667

open Module
open scoped Classical NNReal

theorem w763291 : w187602 := by
  intro w265480 K w733344 w293067 w425014 L Ω F _ _ _ _ _ _ t ht X b S M hP s G T Z y hs hG hT hg hn hy
  have cl := w265480.w482450
  have w277002 : ∀ β ∈ S.v259673, M.w199037 s G β ≠ 0 := fun β hβ => by
    have : M.v β.1 ((s β.1)⁻¹ • G β) = 1 := by
      rw [hP.tow398337.w098248, (hG β hβ).2, map_inv₀, inv_mul_cancel₀ (by simpa using hs _)]
    exact (hP.tow398337.w978195 this.le).1 this
  have ex : ∀ i, ∃ E : v211053 L (S.K i), (∀ P, ⟨i, P⟩ ∈ S.v259673 → E P = P.v121985 (M.w199037 s G ⟨i, P⟩)) ∧
      (∀ P, ⟨i, P⟩ ∉ S.v259673 → (i ∈ T ∨ ⟨i, P⟩ ∈ Z → E P = 0) ∧ P.v494659 (-E P) (y i)) ∧
      (i ∉ T → S.d i < E.v957260) := fun i => by
    obtain ⟨E, hE⟩ : ∃ E : v211053 L (S.K i), ∀ P, E P =
        if ⟨i, P⟩ ∈ S.v259673 then P.v121985 (M.w199037 s G ⟨i, P⟩) else max 0 (-P.v121985 (y i)) := by
      have fin : {P : w877358 L (S.K i) | P.v121985 (y i) ≠ 0}.Finite := by
        by_cases h : y i = 0
        · simp [h, w877358.v511322]
        · exact cl.w907986 _ _ _ h
      refine ⟨_, v211053.w436091 _ ((fin.union (S.v259673.finite_toSet.preimage
        (sigma_mk_injective (β := fun i => w877358 L (S.K i)) (i := i)).injOn)).subset fun P hP => ?_)⟩
      rw [Function.mem_support] at hP
      split_ifs at hP with c
      exacts [Or.inr c, Or.inl fun h => hP (by simp [h])]
    have z : ∀ P, ⟨i, P⟩ ∉ S.v259673 → i ∈ T ∨ ⟨i, P⟩ ∈ Z → E P = 0 := fun P h h' => by
      rw [hE, if_neg h]
      rcases hy _ h h' with c | c
      · simp [show y i = 0 from c, w877358.v511322]
      · exact max_eq_left (neg_nonpos.2 c)
    by_cases hi : i ∈ T
    · refine ⟨E, fun P h => by rw [hE, if_pos h], fun P h => ⟨z P h, Or.inr ?_⟩, fun h => absurd hi h⟩
      rw [hE, if_neg h]
      omega
    obtain ⟨Q, hQ, hQ'⟩ := (S.w883876 cl.w807625 i).exists_notMem_finite
      (Z.finite_toSet.preimage (sigma_mk_injective (β := fun i => w877358 L (S.K i)) (i := i)).injOn)
    refine ⟨E + Finsupp.single Q (|S.d i - E.v957260| + 1), fun P h => ?_, fun P h => ⟨fun h' => ?_, Or.inr ?_⟩,
      fun _ => ?_⟩
    · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne fun c : P = Q => hQ (c ▸ h), hE, if_pos h, add_zero]
    · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne fun c : P = Q => hQ' (c ▸ h'.resolve_left hi), z P h h', add_zero]
    · have := abs_nonneg (S.d i - E.v957260)
      rw [Finsupp.add_apply, hE, if_neg h, Finsupp.single_apply]
      split_ifs <;> omega
    · have := le_abs_self (S.d i - E.v957260)
      rw [v211053.w763942, v211053.v957260.eq_1 (Finsupp.single _ _), Finsupp.sum_single_index rfl]
      omega
  choose E w926895 E2 w209888 using ex
  obtain ⟨D, d1, d2, d3, w485701⟩ := w425014 L Ω F t ht X b S M hP s G E hs fun β hβ =>
    ⟨(hG β hβ).1, (hG β hβ).2, (w926895 _ _ hβ).symm⟩
  have e1 := w733344 L S 1 E (M.w199037 s G) T (one_mul 1) (fun β hβ => ⟨w277002 β hβ, (w926895 _ _ hβ).symm⟩) hT (fun i hi => by
    convert hg i hi
    rw [v211053.v957260, Finsupp.sum_of_support_subset _ (s := S.v259673.preimage (Sigma.mk i) sigma_mk_injective.injOn)
      (fun P h => Finset.mem_preimage.2 (by_contra fun c => Finsupp.mem_support_iff.1 h ((E2 i P c).1 (Or.inl hi))))
      _ (by simp), Finset.sum_congr rfl fun P h => w926895 i P (Finset.mem_preimage.1 h),
      Finset.sum_preimage' (Sigma.mk i) _ _ fun β : S.w931005 => β.2.v121985 (M.w199037 s G β)]
    congr 1
    ext β
    simp [Set.range_sigmaMk]) w209888
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← d1, K.degree L Ω F t ht X b S M hP] at e1
  have e2 := cl.w263489 Ω F X D
  have w942729 : ∀ (q : F) i, q * algebraMap Ω F (s i) = s i • q := fun q i => by rw [mul_comm, Algebra.smul_def]
  have fin : Module.Finite L (Submodule.span L (S.w993481 1 E (M.w199037 s G))) := by
    have : Module.Finite L (Submodule.pi Set.univ fun i => w169090 L (E i)) :=
      Module.Finite.iff_fg.2 (Submodule.fg_pi fun i => Module.Finite.iff_fg.1 (cl.w581873 _ _ _))
    exact Submodule.finiteDimensional_of_le (S₂ := Submodule.pi Set.univ fun i => w169090 L (E i))
      (Submodule.span_le.2 fun q hq i _ => hq.1 i)
  obtain ⟨a, ha, h⟩ := (w293067 L Ω F t ht X b S M hP (fun i => algebraMap Ω F (s i)) (w169090 Ω D) _
    (fun h => hs S.pos.some (by simpa using congrFun h _)) (cl.w581873 _ _ _) fin fun q hq w573381 => by
      simp only [w942729] at w573381 ⊢
      exact Submodule.subset_span (w485701 q hq w573381)).2 (by omega) y (Submodule.subset_span
    ⟨fun i => (cl.w335429 _ _ _ _).2 fun P => by
      by_cases c : (⟨i, P⟩ : S.w931005) ∈ S.v259673
      · refine (eq_or_ne _ 0).imp_right fun h0 => ?_
        have := (hn _ c).1
        rw [w877358.w428718 _ (mul_ne_zero h0 (w277002 _ c)), cl.w633397 _ _ _ _ _ h0 (w277002 _ c)] at this
        rwa [w926895 i P c, neg_le_iff_add_nonneg]
      · exact (E2 i P c).2, fun β hβ => by rw [one_mul, (hn β hβ).2]⟩)
  rw [cl.w335429] at ha
  refine ⟨a, by simpa only [w942729] using h, fun β hβ x hx => ?_, fun β hβ h' x hx => ?_⟩
  · simpa using x.w058150 cl.w633397 (ha x) (Or.inr (d2 β hβ x hx).le)
  · obtain rfl : M.sp x = β := hx.elim id fun h => h.trans (S.w104225.1 hβ)
    simpa [d3 x hβ ((E2 _ _ hβ).1 h')] using ha x

end w439130.w902588.w880667
