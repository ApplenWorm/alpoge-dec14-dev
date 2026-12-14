import P.M20203
import P.M49711
import P.M32220

noncomputable section

namespace w439130.w902588.v349236

open Module
open scoped NNReal Classical

theorem w112543 : w617468 := by
  intro G L Ω F _ _ _ _ _ _ t hB X b S M hM
  have hC := G.w482450
  have hR := G.w246212.mean L Ω t hB
  have hV := hM.tow398337
  have nz : ∀ {i a}, M.v i a = 1 → a ≠ 0 := fun h e => by simp [e] at h
  have v1 : ∀ β, M.v β.1 (M.par β) = 1 := fun β => (hV.w978195 (hM.par β).1.2.1).mpr fun h => by
    have := (hM.par β).2.1
    rw [h, w877358.v511322] at this
    exact zero_ne_one this
  have v2 : ∀ β c, M.par β * M.par (S.w224517 β) = algebraMap Ω F c → M.v (S.w224517 β).1 (M.par β) = b.1 c := by
    intro β c h
    rw [← hV.ext (S.w224517 β).1, ← h, map_mul, v1, mul_one]
  have reg : ∀ β ξ x, M.Over x β → x.v494659 0 (M.par β - algebraMap Ω F ξ) := fun β ξ x hx =>
    x.w305260 hC.w633397 hC.w252861 ((hM.par β).1.1 x hx) (x.w133803 hC.w041664 _)
  have w641148 : ∀ (γ : S.w931005) (a : F) (ξ : Ω), ξ ≠ 0 → M.v γ.1 (ξ⁻¹ • a) ≤ 1 → γ.2.v494659 1 (M.red γ.1 (ξ⁻¹ • a)) →
      M.v γ.1 ((-ξ⁻¹) • (a - algebraMap Ω F ξ)) = 1 ∧
        γ.2.v121985 (M.red γ.1 ((-ξ⁻¹) • (a - algebraMap Ω F ξ))) = 0 := by
    intro γ a ξ h0 h1 h2
    have e : (-ξ⁻¹) • (a - algebraMap Ω F ξ) = 1 - ξ⁻¹ • a := by
      rw [neg_smul, smul_sub, neg_sub, Algebra.smul_def ξ⁻¹ (algebraMap Ω F ξ), ← map_mul, inv_mul_cancel₀ h0, map_one]
    have h3 : γ.2.v494659 1 (M.red γ.1 (1 - ξ⁻¹ • a) - 1) := by
      rw [hV.w286203 (map_one _).le h1, hV.w668737, sub_sub_cancel_left]
      exact γ.2.w621548 hC.w633397 h2
    rw [e]
    exact ⟨(hV.w978195 (hV.w719955 (map_one _).le h1)).mpr (γ.2.w777748 hC h3),
      γ.2.w990165 hC h3⟩
  have w361913 : ∀ β ξ (c : Ω), (β ∈ S.v259673 → M.v (S.w224517 β).1 (M.par β) < b.1 ξ) →
      M.v β.1 (c • (M.par β - algebraMap Ω F ξ)) = 1 →
      M.w361913 β (M.par β - algebraMap Ω F ξ) = β.2.v121985 (M.red β.1 (c • (M.par β - algebraMap Ω F ξ))) := by
    intro β ξ c h hc
    by_cases hβ : β ∈ S.v259673
    · have hp : 0 < b.1 ξ := zero_le.trans_lt (h hβ)
      have h1 : M.v (S.w224517 β).1 (ξ⁻¹ • M.par β) < 1 := by
        rw [hV.w098248, map_inv₀, inv_mul_lt_one₀ hp]
        exact h hβ
      obtain ⟨h2, h3⟩ := w641148 (S.w224517 β) (M.par β) ξ ((map_ne_zero _).mp hp.ne') h1.le
        (.inl ((hV.w156057 _ _ h1.le).mpr h1))
      have := hM.slope β _ c _ hc h2
      rwa [h3, ite_self, add_zero] at this
    · have := hM.slope β _ c c hc (by rwa [S.w104225.mp hβ])
      rwa [if_neg hβ, add_zero] at this
  have small : ∀ β x, M.Over x β → b.1 (x.val (M.par β)) < 1 := by
    intro β x hx
    by_contra h
    rw [not_lt] at h
    have hp := zero_lt_one.trans_le h
    have h0 : b.1 (x.val (M.par β))⁻¹ ≤ 1 := by rwa [map_inv₀, inv_le_one₀ hp]
    obtain ⟨l, hl⟩ := hR.residue b _ h0
    obtain ⟨h2, h3⟩ := w641148 β (M.par β) _ ((map_ne_zero _).mp hp.ne') (by rwa [hV.w098248, v1, mul_one]) (by
      rw [Algebra.smul_def, hV.w574632 _ _ _ ((hV.ext _ _).le.trans h0) (v1 β).le,
        hV.w692426 (b.v179990 l) hl]
      exact zero_add (1 : ℤ) ▸ β.2.w058150 hC.w633397 (β.2.w133803 hC.w041664 l) (.inr (hM.par β).2.1.ge))
    have h4 := w361913 β _ _ (fun hβ => by
      obtain ⟨c, -, hc, hxy⟩ := (hM.par β).2.2 hβ
      exact (v2 β c hxy).trans_lt (hc.trans_le h)) h2
    have a0 := right_ne_zero_of_smul (nz h2)
    have h5 := M.w571649 hC a0 (reg β _) hx
    have w911673 := (x.w424189 hC ((hM.par β).1.1 x hx)).resolve_left a0
    omega
  intro β
  have one : ∀ ξ, M.w698470 b.1 β ξ → M.par β - algebraMap Ω F ξ ≠ 0 ∧ M.w361913 β (M.par β - algebraMap Ω F ξ) = 1 := by
    intro ξ h
    have h1 : M.v β.1 (algebraMap Ω F ξ) < 1 := (hV.ext _ _).trans_lt h.1
    have h2 : M.red β.1 (M.par β - algebraMap Ω F ξ) = M.red β.1 (M.par β) := by
      rw [hV.w286203 (v1 β).le h1.le, (hV.w156057 _ _ h1.le).mpr h1, sub_zero]
    have h3 := (hV.w978195 (hV.w719955 (v1 β).le h1.le)).mpr (h2 ▸ (hV.w978195 (v1 β).le).mp (v1 β))
    exact ⟨nz h3, by rw [w361913 β ξ 1 h.2 (by rwa [one_smul]), one_smul, h2, (hM.par β).2.1]⟩
  have first : ∀ x, M.Over x β → M.w698470 b.1 β (x.val (M.par β)) ∧
      x.v121985 (M.par β - algebraMap Ω F (x.val (M.par β))) = 1 := by
    intro x hx
    have hm : M.w698470 b.1 β (x.val (M.par β)) := ⟨small β x hx, fun hβ => by
      obtain ⟨c, hc0, -, hxy⟩ := (hM.par β).2.2 hβ
      have hx' := M.w506214.mpr hx
      have h1 := x.v939105 hC.w633397 hC.w252861 hC.w041664 hC.w701526 ((hM.par β).1.1 x hx) ((hM.par _).1.1 x hx')
      rw [hxy, x.w154774 hC.w633397 hC.w252861 hC.w041664 hC.w701526] at h1
      rw [v2 β c hxy, h1, map_mul]
      exact mul_lt_of_lt_one_right (pos_iff_ne_zero.mpr ((map_ne_zero _).mpr (left_ne_zero_of_mul (h1 ▸ hc0))))
        (small _ x hx')⟩
    obtain ⟨a0, a1⟩ := one _ hm
    exact ⟨hm, le_antisymm (a1 ▸ M.w571649 hC a0 (reg β _) hx)
      ((x.w424189 hC ((hM.par β).1.1 x hx)).resolve_left a0)⟩
  refine ⟨first, fun ξ hξ => ?_, v1 β, fun hβ => ?_⟩
  · obtain ⟨a0, a1⟩ := one ξ hξ
    obtain ⟨y, hy, hy0⟩ : ∃ y, M.Over y β ∧ y.v121985 (M.par β - algebraMap Ω F ξ) ≠ 0 := by
      by_contra h
      have := (M.w858756 hC a0 (reg β ξ)).mpr fun x hx => not_not.mp fun h' => h ⟨x, hx, h'⟩
      omega
    have w223984 := (reg β ξ y hy).resolve_left a0
    refine ⟨y, ⟨hy, y.v994837 hC.w633397 hC.w252861 hC.w041664 hC.w701526 (.inr (by omega))⟩, ?_⟩
    rintro x ⟨hx, rfl⟩
    by_contra w713276
    have x1 := (first x hx).2
    have hs := Finset.sum_le_sum_of_subset_of_nonneg (s := {x, y}) (t := (hC.w907986 Ω F _ a0).toFinset)
      (f := fun z => if M.Over z β then z.v121985 (M.par β - algebraMap Ω F (x.val (M.par β))) else 0)
      (by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · simp [x1]
        · simpa [Finset.mem_singleton.mp hz] using hy0)
      fun z _ _ => M.w816720 (reg β _) a0 z
    rw [← M.w151807 hC β a0, Finset.sum_pair w713276, if_pos hx, if_pos hy] at hs
    omega
  · obtain ⟨c, hc0, hc, hxy⟩ := (hM.par β).2.2 hβ
    have h1 := v2 (S.w224517 β) c (by rwa [S.w460929, mul_comm])
    unfold w289150.v725453
    rw [h1, v2 β c hxy]
    exact ⟨(w607921 ((map_ne_zero _).mpr hc0)).mpr hc, rfl⟩

end w439130.w902588.v349236
