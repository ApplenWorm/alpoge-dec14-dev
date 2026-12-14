import P.M20203
import P.M49711
import P.M32220

namespace w439130.w902588.v349236

open Module
open scoped NNReal Classical

theorem v427285 : w351401 := by
  intro G hS hG w415612 hO L Ω F _ _ _ _ _ _ t hB X b S M hM
  have cl := G.w482450
  have hV := hM.tow398337
  obtain ⟨h1, h2⟩ := hG L Ω F t hB X b
  have hz : ∀ i, X.D (M.z i) ^ (-1 : ℤ) ≠ 0 := fun i => zpow_ne_zero _ (h1 _ _ (h2 S _ hV i).1).1
  choose c _ hc using fun i => hV.w130503 (h2 S _ hV i).2.1 (hz i)
  have h0 : ∀ i, M.red i (c i • X.D (M.z i) ^ (-1 : ℤ)) ≠ 0 := fun i => (hV.w978195 (hc i).le).1 (hc i)
  let E : ∀ i, v211053 L (S.K i) := fun i => v964276 L (M.red i (c i • X.D (M.z i) ^ (-1 : ℤ))) + ((S.X i).K + S.w426872 i)
  have key : ∀ β : S.w931005, M.v β.1 (c β.1 • M.gen X β) = 1 ∧ β.2.v121985 (M.red β.1 (c β.1 • M.gen X β)) = E β.1 β.2 := by
    intro β
    obtain ⟨-, g1, -, g2⟩ := w415612 L Ω F t hB X b S M hM β
    obtain ⟨w731638, w969539⟩ := (hS L S).2.2.1 β
    have e : c β.1 • M.gen X β = c β.1 • X.D (M.z β.1) ^ (-1 : ℤ) * (M.gen X β / X.D (M.z β.1) ^ (-1 : ℤ)) := by
      rw [smul_mul_assoc, mul_div_cancel₀ _ (hz _)]
    have w120277 : M.w785338 X (-1) (M.gen X β) β.1 ≠ 0 := (hV.w978195 g1.le).1 g1
    rw [β.2.w620740 cl.w633397 w120277 w731638, sub_eq_zero] at g2
    refine ⟨by rw [e, map_mul, hc, one_mul]; exact g1, ?_⟩
    rw [e, hV.w574632 _ _ _ (hc _).le g1.le, Finsupp.add_apply, Finsupp.add_apply, v432712 cl.w907986 (h0 _),
      ← w969539, ← g2]
    exact cl.w633397 _ _ _ _ _ (h0 _) w120277
  let φ : S.w931005 → ℤ := fun β => M.v892529 β X.K - E β.1 β.2
  have up : ∀ β, ∑ᶠ (x) (_ : M.Over x β), x.v121985 (M.gen X β) =
      M.v892529 β X.K + if β ∈ S.v259673 then M.v892529 (S.w224517 β) X.K else 0 := fun β => by
    rw [← M.w923945]
    exact finsum_congr fun x => finsum_congr fun hx => (w415612 L Ω F t hB X b S M hM β).1 x hx
  have smooth : ∀ β ∉ S.v259673, φ β = 0 := fun β hβ => by
    have := hM.slope β _ _ (c β.1) (key β).1 (by rw [S.w104225.1 hβ]; exact (key β).1)
    rw [up, if_neg hβ, if_neg hβ, (key β).2] at this
    simp only [φ]
    omega
  have node : ∀ β ∈ S.v259673, φ β + φ (S.w224517 β) = 0 := fun β hβ => by
    have e : -c (S.w224517 β).1 • M.gen X β = c (S.w224517 β).1 • M.gen X (S.w224517 β) := by
      rw [(hO L Ω F t hB X b S M hM β hβ).1, neg_smul, smul_neg]
    have := hM.slope β _ _ (-c (S.w224517 β).1) (key β).1 (e ▸ (key _).1)
    rw [up, if_pos hβ, if_pos hβ, (key β).2, e, (key _).2] at this
    simp only [φ]
    omega
  let T : Finset S.w931005 := S.v259673 ∪ (X.K.support.image M.sp ∪ Finset.univ.sigma fun i => (E i).support)
  have s1 := M.w349237 X.K T fun x hx =>
    Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))
  have s2 := S.w231806 E T fun i P h => Finset.mem_union_right _ (Finset.mem_union_right _
    (Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finsupp.mem_support_iff.2 h⟩))
  have w624511 : ∑ β ∈ S.v259673, φ β = ∑ β ∈ T, φ β := Finset.sum_subset Finset.subset_union_left fun β _ h => smooth β h
  have w886459 := Finset.sum_eq_zero node
  rw [Finset.sum_add_distrib, S.w153700, w624511, Finset.sum_sub_distrib, ← s1, ← s2, cl.w350606] at w886459
  have w407511 : ∑ i, (E i).v957260 = ∑ i, S.d i := Finset.sum_congr rfl fun i _ => by
    rw [v211053.w763942, cl.w962636 _ _ _ (h0 i), zero_add]
    rfl
  change ∑ i, S.d i = 2 * w236986 Ω F - 2
  omega

end w439130.w902588.v349236
