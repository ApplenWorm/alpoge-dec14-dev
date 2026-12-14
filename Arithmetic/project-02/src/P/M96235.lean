import P.M26994
import P.M85140

namespace w439130.w902588.w880667

open scoped Classical NNReal

theorem w786349 : w707204 := by
  intro w265480 K L Ω F _ _ _ _ _ _ t ht X b S M hP s G E hs hG
  have cl := w265480.w482450
  have hM := K.fill L Ω F t ht X b S M hP
  choose pt w167635 using hM.w571671
  have v1 : ∀ β ∈ S.v259673, M.v β.1 ((s β.1)⁻¹ • G β) = 1 := fun β hβ => by
    rw [hM.tow398337.w098248, (hG β hβ).2.1, map_inv₀, inv_mul_cancel₀ (by simpa using hs _)]
  have w400965 : ∀ β ∈ S.v259673, G β ≠ 0 := fun β hβ h => by simpa [h] using v1 β hβ
  obtain ⟨D, hD⟩ : ∃ D : v211053 Ω F, ∀ x, D x = if M.sp x ∈ S.v259673 then x.v121985 (G (M.sp x)) else
      if x = pt (M.sp x) then E (M.sp x).1 (M.sp x).2 else 0 := by
    refine ⟨_, v211053.w436091 _ (((S.v259673.finite_toSet.biUnion fun β hβ => cl.w907986 Ω F _ (w400965 β hβ)).union
      ((Finset.univ.sigma fun i => (E i).support).finite_toSet.image pt)).subset fun x hx => ?_)⟩
    rw [Function.mem_support] at hx
    split_ifs at hx with c1 c2
    exacts [Or.inl (Set.mem_biUnion (Finset.mem_coe.2 c1) hx), Or.inr ⟨M.sp x, by simpa using hx, c2.symm⟩,
      (hx rfl).elim]
  have w533946 : ∀ β ∈ S.v259673, ∀ x, M.Over x β → D x = x.v121985 (G β) := fun β hβ x hx => by
    rcases hx with h | h <;> rw [hD, h]
    exacts [if_pos hβ, by rw [if_pos (S.w093545.2 hβ), (hG β hβ).1]]
  have w347583 : ∀ β ∉ S.v259673, M.v892529 β D = E β.1 β.2 := fun β hβ => by
    have w628036 : ∀ x, M.Over x β → M.sp x = β := fun x h => h.elim id fun h => h.trans (S.w104225.1 hβ)
    have := M.w923945 D β
    rw [if_neg hβ, add_zero, finsum_eq_single (fun x => ∑ᶠ _ : M.Over x β, D x) (pt β) fun x hx =>
      finsum_eq_if.trans (ite_eq_right_iff.2 fun h => by rw [hD, w628036 x h, if_neg hβ, if_neg hx]),
      finsum_eq_if, if_pos (w167635 β), hD, w628036 _ (w167635 β), if_neg hβ,
      if_pos rfl] at this
    exact this.symm
  refine ⟨D, ?_, w533946, fun x h h' => by rw [hD, if_neg h, h', ite_self], fun a ha w573381 => ?_⟩
  · have sub : S.v259673 ⊆ S.v259673 ∪ (D.support.image M.sp ∪ Finset.univ.sigma fun i => (E i).support) :=
      Finset.subset_union_left
    rw [M.w349237 D _ fun x hx => Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ hx)), S.w231806 E
      (S.v259673 ∪ (D.support.image M.sp ∪ Finset.univ.sigma fun i => (E i).support)) fun i P h => by simp [h],
      ← Finset.sum_sdiff sub, ← Finset.sum_sdiff sub,
      Finset.sum_congr rfl fun β h => w347583 β (Finset.mem_sdiff.1 h).2, add_right_inj]
    have : ∑ β ∈ S.v259673, (M.v892529 β D + M.v892529 (S.w224517 β) D) = ∑ β ∈ S.v259673, (E β.1 β.2 + E (S.w224517 β).1 (S.w224517 β).2) :=
      Finset.sum_congr rfl fun β hβ => by
        have hβ' := S.w093545.2 hβ
        have e1 := M.w923945 D β
        have e2 := hM.slope β (G β) _ _ (v1 β hβ) ((hG β hβ).1 ▸ v1 _ hβ')
        rw [if_pos hβ] at e1 e2
        rw [← e1, finsum_congr fun x => finsum_congr (w533946 β hβ x), e2, ← (hG β hβ).2.2, ← (hG _ hβ').2.2, w289150.w199037,
          w289150.w199037, (hG β hβ).1]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, S.w153700 fun β => M.v892529 β D,
      S.w153700 fun β => E β.1 β.2] at this
    omega
  · rw [cl.w335429] at ha
    have red : ∀ β ∈ S.v259673, M.v β.1 (a * G β) ≤ 1 ∧
        M.red β.1 (a * G β) = M.red β.1 (s β.1 • a) * M.w199037 s G β := fun β hβ => by
      rw [show a * G β = (s β.1 • a) * ((s β.1)⁻¹ • G β) by rw [smul_mul_smul_comm, mul_inv_cancel₀ (hs _), one_smul]]
      exact ⟨hM.tow398337.w585049 (w573381 _) (v1 β hβ).le, hM.w574632 _ _ _ (w573381 _) (v1 β hβ).le⟩
    have mem : ∀ β ∈ S.v259673, a * G β ∈ M.v129527 β := fun β hβ =>
      ⟨fun x hx => by simpa using x.w058150 cl.w633397 (ha x) (Or.inr (w533946 β hβ x hx).le), (red β hβ).1,
        (hG β hβ).1 ▸ (red _ (S.w093545.2 hβ)).1⟩
    refine ⟨fun i => (cl.w335429 _ _ _ _).2 fun P => (eq_or_ne _ 0).imp_right fun h0 => ?_, fun β hβ => ?_⟩
    · by_cases hβ : (⟨i, P⟩ : S.w931005) ∈ S.v259673
      · have w277002 : M.w199037 s G ⟨i, P⟩ ≠ 0 := (hM.tow398337.w978195 (v1 _ hβ).le).1 (v1 _ hβ)
        have := (hM.value _ _ (mem _ hβ)).1
        rw [(red _ hβ).2, w877358.w428718 _ (mul_ne_zero h0 w277002), cl.w633397 _ _ _ _ _ h0 w277002, (hG _ hβ).2.2] at this
        exact neg_le_iff_add_nonneg.2 this
      · have u1 := (hM.tow398337.w978195 (w573381 i)).2 h0
        have a0 : a ≠ 0 := fun h => by simp [h] at u1
        have e1 := hM.slope ⟨i, P⟩ a _ (s i) u1 (by rwa [S.w104225.1 hβ])
        have e2 := M.w923945 (v964276 Ω a) ⟨i, P⟩
        simp only [if_neg hβ, add_zero, v432712 cl.w907986 a0] at e1 e2
        have w694113 : M.v892529 ⟨i, P⟩ (v964276 Ω a + D) = M.v892529 ⟨i, P⟩ (v964276 Ω a) + M.v892529 ⟨i, P⟩ D :=
          Finsupp.sum_add_index' (by simp) fun _ _ _ => by split_ifs <;> simp
        rw [neg_le_iff_add_nonneg, ← e1, e2, ← w347583 _ hβ, ← w694113]
        refine Finset.sum_nonneg fun x _ => ?_
        have := (x.w428718 a0).1 (ha x)
        simp only [Finsupp.add_apply, v432712 cl.w907986 a0]
        split_ifs <;> omega
    · rw [one_mul, ← (red β hβ).2, ← (red _ (S.w093545.2 hβ)).2, (hG β hβ).1]
      exact hM.w901253 b.2.1 (mem β hβ)

end w439130.w902588.w880667
