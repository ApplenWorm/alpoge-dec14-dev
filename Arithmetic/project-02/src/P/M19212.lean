import P.M70914
import P.M13587

namespace w439130.w902588.v878938

open Module TensorProduct
open scoped NNReal Classical

theorem w381792 : w476607 := by
  intro hc hD k F _ _ _ _ X hg Q
  have hM := hc.w633397
  have hA := hc.w252861
  have hC := hc.w041664
  have hV := hc.w701526
  have w253639 : Function.Injective Q.j := Q.j.toRingHom.injective
  have w833129 : ∀ f : F, f ≠ 0 → Q.j f ≠ 0 := fun f hf h => hf (w253639 (h.trans (map_zero Q.j).symm))
  have w881154 : ∀ P' P, Q.w652623 P' P → Q.Y.K P' = X.K P ∧ ¬Q.w345138 P' ∧
      ∀ f, P.v494659 0 f → P'.val (Q.j f) = algebraMap k Q.Φ (P.val f) := by
    intro P' P hab
    have hab' : ∀ f, P'.v121985 (Q.j f) = P.v121985 f := hab
    have hz := P.w768506 hc.w477299
    have w333658 := P.w211839 hc.w477299
    have hz' : P'.v121985 (Q.j P.v901826) = 1 := (hab' _).trans hz
    refine ⟨?_, ?_, ?_⟩
    · rw [hc.w381394 _ _ Q.Y P' _ hz', Q.frame.2, hab', hc.w381394 k F X P _ hz]
    · intro hm
      have hm' : ∀ f, P'.v494659 0 (Q.j f) := hm
      have h1 := hm' P.v901826⁻¹
      have h2 : P'.v121985 (Q.j P.v901826⁻¹) = -1 := by rw [hab', P.w926864 hM w333658, hz]
      rcases h1 with h1 | h1
      · exact w833129 _ (inv_ne_zero w333658) h1
      · omega
    · intro f hf
      apply P'.v994837 hM hA hC hV
      have h1 := P.w086193 hV hf
      have he : Q.j f - algebraMap Q.Φ Q.G (algebraMap k Q.Φ (P.val f)) =
          Q.j (f - algebraMap k F (P.val f)) := by
        rw [map_sub, AlgHom.commutes, IsScalarTower.algebraMap_apply k Q.Φ Q.G]
      rw [he]
      rcases h1 with h1 | h1
      · left; rw [h1, map_zero]
      · right; rw [hab']; exact h1
  have w594773 : ∀ P', Q.w345138 P' → ∀ f, P'.v121985 (Q.j f) = 0 := by
    intro P' hm f
    have hm' : ∀ f, P'.v494659 0 (Q.j f) := hm
    by_cases hf : f = 0
    · rw [hf, map_zero, P'.v511322]
    · have h1 := (P'.w428718 (w833129 f hf)).1 (hm' f)
      have h2 := (P'.w428718 (w833129 _ (inv_ne_zero hf))).1 (hm' f⁻¹)
      rw [map_inv₀, P'.w926864 hM (w833129 f hf)] at h2
      omega
  have w729795 : ∀ P', Q.w345138 P' → 0 ≤ Q.Y.K P' := by
    intro P' hm
    have hm' : ∀ f, P'.v494659 0 (Q.j f) := hm
    have hz := P'.w768506 hc.w477299
    have hDz := Frame.w489988 hC hc.w348956 hc.w302471 Q.Y P' hz
    have hx : P'.v494659 0 Q.Y.x := by rw [Q.frame.1]; exact hm' X.x
    have h1 := ((hD Q.Φ Q.G Q.Y P' _ hz).2 Q.Y.x hx).1 1
    have h2 : ((Q.Y.D P'.v901826)⁻¹ • Q.Y.D)^[1] Q.Y.x = (Q.Y.D P'.v901826)⁻¹ := by
      rw [Function.iterate_one, Derivation.smul_apply, Q.Y.hD, smul_eq_mul, mul_one]
    rw [h2, P'.w428718 (inv_ne_zero hDz), P'.w926864 hM hDz] at h1
    rw [hc.w381394 _ _ Q.Y P' _ hz]
    omega
  obtain ⟨up, w974735⟩ : ∃ up : w877358 k F → w877358 Q.Φ Q.G, ∀ P, Q.w652623 (up P) P :=
    ⟨fun P => Classical.choose (Q.above P).exists, fun P => Classical.choose_spec (Q.above P).exists⟩
  have w147086 : ∀ P P', Q.w652623 P' P → P' = up P := fun P P' h => (Q.above P).unique h (w974735 P)
  have w444082 : ∀ P' P₁ P₂, Q.w652623 P' P₁ → Q.w652623 P' P₂ → P₁ = P₂ := by
    intro P' P₁ P₂ h₁ h₂
    have h₁' : ∀ f, P'.v121985 (Q.j f) = P₁.v121985 f := h₁
    have h₂' : ∀ f, P'.v121985 (Q.j f) = P₂.v121985 f := h₂
    apply w877358.w906786
    ext f
    rw [hc.w130204 k F P₁ f, hc.w130204 k F P₂ f]
    unfold w877358.v494659
    rw [← h₁' f, ← h₂' f]
  have w785681 : ∀ P', Q.w345138 P' → Q.Y.K P' = 0 := by
    have w795580 : Q.Y.K.v957260 = X.K.v957260 := by
      rw [hc.w350606 _ _ Q.Y, hc.w350606 k F X, Q.w858492]
    have hsplit := Finset.sum_filter_add_sum_filter_not Q.Y.K.support (fun P' => ∃ P, Q.w652623 P' P)
      (fun P' => Q.Y.K P')
    have w102701 : Q.Y.K.support.filter (fun P' => ∃ P, Q.w652623 P' P) = X.K.support.image up := by
      ext P'
      simp only [Finset.mem_filter, Finsupp.mem_support_iff, Finset.mem_image]
      constructor
      · rintro ⟨h0, P, hP⟩
        refine ⟨P, ?_, (w147086 P P' hP).symm⟩
        rwa [← (w881154 P' P hP).1]
      · rintro ⟨P, hP, rfl⟩
        exact ⟨by rwa [(w881154 _ P (w974735 P)).1], P, w974735 P⟩
    have w311473 : X.K.v957260 = ∑ P ∈ X.K.support, X.K P := rfl
    have w879496 : Q.Y.K.v957260 = ∑ P' ∈ Q.Y.K.support, Q.Y.K P' := rfl
    have hsum : ∑ P' ∈ X.K.support.image up, Q.Y.K P' = X.K.v957260 := by
      rw [Finset.sum_image (fun P₁ _ P₂ _ h => w444082 _ P₁ P₂ (w974735 P₁) (by rw [h]; exact w974735 P₂)), w311473]
      exact Finset.sum_congr rfl fun P _ => (w881154 _ P (w974735 P)).1
    have w220781 : ∑ P' ∈ Q.Y.K.support.filter (fun P' => ¬∃ P, Q.w652623 P' P), Q.Y.K P' = 0 := by
      rw [w102701, hsum] at hsplit
      linarith
    have hnn : ∀ x ∈ Q.Y.K.support.filter (fun P' => ¬∃ P, Q.w652623 P' P), 0 ≤ Q.Y.K x := by
      intro x hx
      have hx' := (Finset.mem_filter.1 hx).2
      rcases Q.w683356 x with ⟨P, hP⟩ | h
      · exact absurd ⟨P, hP⟩ hx'
      · exact w729795 x h
    intro P' hm
    by_contra w713276
    have hnot : ¬∃ P, Q.w652623 P' P := fun ⟨P, hP⟩ => (w881154 P' P hP).2.1 hm
    have hmem : P' ∈ Q.Y.K.support.filter (fun P' => ¬∃ P, Q.w652623 P' P) :=
      Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 w713276, hnot⟩
    exact w713276 ((Finset.sum_eq_zero_iff_of_nonneg hnn).1 w220781 P' hmem)
  refine ⟨w881154, fun P' hm => ⟨w785681 P' hm, ?_, w594773 P' hm, ?_⟩⟩
  · have hm' : ∀ f, P'.v494659 0 (Q.j f) := hm
    have hz := P'.w768506 hc.w477299
    have hDz := Frame.w489988 hC hc.w348956 hc.w302471 Q.Y P' hz
    have hx : P'.v494659 0 Q.Y.x := by rw [Q.frame.1]; exact hm' X.x
    obtain ⟨w, hw⟩ : ∃ w, w = Q.Y.x - algebraMap Q.Φ Q.G (P'.val Q.Y.x) := ⟨_, rfl⟩
    rw [← hw]
    have hw1 : P'.v494659 1 w := hw ▸ P'.w086193 hV hx
    have w188873 : Q.Y.D w = 1 := by rw [hw, map_sub, Q.Y.hD, Derivation.map_algebraMap, sub_zero]
    have hw0 : w ≠ 0 := fun h => by rw [h, map_zero] at w188873; exact zero_ne_one w188873
    have hwo : 1 ≤ P'.v121985 w := (P'.w428718 hw0).1 hw1
    have w852336 : (((Q.Y.D P'.v901826)⁻¹ • Q.Y.D).restrictScalars ℤ) P'.v901826 = 1 := by
      show (Q.Y.D P'.v901826)⁻¹ • Q.Y.D P'.v901826 = 1
      rw [smul_eq_mul, inv_mul_cancel₀ hDz]
    have haw : (((Q.Y.D P'.v901826)⁻¹ • Q.Y.D).restrictScalars ℤ) w = (Q.Y.D P'.v901826)⁻¹ := by
      show (Q.Y.D P'.v901826)⁻¹ • Q.Y.D w = _
      rw [w188873, smul_eq_mul, mul_one]
    have h3 := (((hD Q.Φ Q.G Q.Y P' _ hz).1 0 _ (w004236 _)).2.2 (by rw [w852336]; exact one_ne_zero)
      (by rw [w852336, P'.v976526 hM]) w (by omega)).2
    rw [haw, P'.w926864 hM hDz, ← hc.w381394 _ _ Q.Y P' _ hz, w785681 P' hm] at h3
    omega
  · have hm' : ∀ f, P'.v494659 0 (Q.j f) := hm
    refine ⟨{ toFun := fun f => P'.val (Q.j f)
              map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_, commutes' := ?_ },
      fun f => rfl⟩
    · show P'.val (Q.j 1) = 1
      rw [map_one, ← map_one (algebraMap Q.Φ Q.G), P'.w154774 hM hA hC hV]
    · intro a b
      show P'.val (Q.j (a * b)) = P'.val (Q.j a) * P'.val (Q.j b)
      rw [map_mul, P'.v939105 hM hA hC hV (hm' a) (hm' b)]
    · show P'.val (Q.j 0) = 0
      rw [map_zero, ← map_zero (algebraMap Q.Φ Q.G), P'.w154774 hM hA hC hV]
    · intro a b
      show P'.val (Q.j (a + b)) = P'.val (Q.j a) + P'.val (Q.j b)
      rw [map_add, P'.v854966 hM hA hC hV (hm' a) (hm' b)]
    · intro c
      show P'.val (Q.j (algebraMap k F c)) = algebraMap k Q.Φ c
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply k Q.Φ Q.G, P'.w154774 hM hA hC hV]

end w439130.w902588.v878938
