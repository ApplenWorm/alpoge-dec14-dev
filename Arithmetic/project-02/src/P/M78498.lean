module

public import P.M69465

@[expose] public section

open Finset

namespace w357961.w417094.v232698
open v651840 w552359

variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] [Fintype Ω] [Inhabited P]
  (D : v232698 P Z Ω)

theorem w818397 : ∃ ψ : w662671 ℚ (P ⊕ Z) → ℝ, w467740 ψ ∧ (∀ W : w662671 ℚ (P ⊕ Z), W.f ≠ 0 → ψ W ≤ D.u W.f) ∧
    (∀ x : w048932 P, x.T ≠ 0 → Real.exp (D.F.val x / D.G) ≤ ψ (w482155 (push (Sum.inl ∘ x.y) x.T))) ∧
    ∀ S T : w662671 ℚ (P ⊕ Z), w451035 D.O S.f T.f → ψ S ≤ ψ T := by
  have drop : ∀ U : w662671 ℚ (P ⊕ Z), w357961.v949032 U.f (1 * U).f := fun U =>
    w357961.v949032.sub' (fun _ a => ((), a)) fun _ => (one_mul _).symm
  have pad : ∀ U : w662671 ℚ (P ⊕ Z), w357961.v949032 (1 * U).f U.f := fun U =>
    w357961.v949032.sub' (fun _ => Prod.snd) fun _ => one_mul _
  obtain ⟨ψ, hψ, H⟩ := (w028164 (D := D)).v657442 w028058
    {r | (∃ W : w662671 ℚ (P ⊕ Z), W.f ≠ 0 ∧ r = (1, W, D.u W.f, 1)) ∨
      (∃ x : w048932 P, x.T ≠ 0 ∧ r = (Real.exp (D.F.val x / D.G), 1, 1, w482155 (push (Sum.inl ∘ x.y) x.T))) ∨
      ∃ S T : w662671 ℚ (P ⊕ Z), w451035 D.O S.f T.f ∧ r = (1, S, 1, T)} (by
      rintro _ (⟨W, hW, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨S, T, h, rfl⟩) U <;> simp only [one_mul]
      · exact w271060 (D.w808136 hW ▸ Real.exp_pos _) fun r hr => (hr.v163401 (drop U)).w336493 W.f
      · have hφ : D.φ (push x.y x.T) = Real.exp (D.F.val x / D.G) := by rw [φ, D.F.push']; rfl
        have move : w357961.v949032 (push Sum.inl (push x.y x.T)) (push (Sum.inl ∘ x.y : x.V → P ⊕ Z) x.T) :=
          w357961.v949032.sub' (fun _ a v => a (x.y v) v) fun _ => rfl
        rw [← hφ, ← le_inv_mul_iff₀ (D.w686069 _)]
        exact w271060 (inv_pos.2 (D.w686069 _)) fun r hr =>
          ((hr.v163401 (move.w595371 (w357961.v949032.v419109 U.f))).w912820 (w081962 hx _)).v163401 (pad U)
      · exact w676306 fun r hr => w458584 (w240394.w982525 h hr))
  refine ⟨ψ, hψ, fun W hW => ?_, fun x hx => ?_, fun S T h => ?_⟩
  · simpa [hψ.one] using H _ (.inl ⟨W, hW, rfl⟩)
  · simpa [hψ.one] using H _ (.inr (.inl ⟨x, hx, rfl⟩))
  · simpa using H _ (.inr (.inr ⟨S, T, h, rfl⟩))

theorem w298382 : ∃ G : v412880 (P ⊕ Z), G.v974137 D.O ∧ G.v663963 Sum.inl = D.F ∧ ∀ x, G.val x ≤ v463997 D.F D.w D.σ x := by
  obtain ⟨ψ, hψ, hu, hφ, w245098⟩ := D.w818397
  obtain ⟨G, hG⟩ := v412880.w121296 hψ
  have hpos : ∀ x : w048932 (P ⊕ Z), x.T ≠ 0 → 0 < ψ (w482155 (push x.y x.T)) := fun x hx =>
    let ⟨t, ht⟩ := Function.ne_iff.1 (w081962 hx x.y)
    one_pos.trans_le (hψ.v207317 _ t ht)
  have w736210 : ∀ {Q : Type} (H : v412880 Q) (x : w048932 Q), x.T = 0 → H.val x = 0 := fun H x hx =>
    (congrArg (fun T => H.val (w156992 T x.y)) hx).trans (H.zero _)
  have upper : ∀ x, (G.v563462 _ D.w117586.le).val x ≤ v463997 D.F D.w D.σ x := fun x => by
    by_cases hx : x.T = 0
    · exact (w736210 _ x hx).trans_le (w025324 _ _ D.nonneg x)
    rw [v412880.w068595, hG, ← le_div_iff₀' D.w117586, ← w693421, Real.log_le_iff_le_exp (hpos x hx)]
    exact (hu _ (w081962 hx _)).trans_eq (D.w808136 (w081962 hx _))
  refine ⟨G.v563462 _ D.w117586.le, v412880.v974137.v563462 (fun {V} _ _ _ _ _ _ S T y _ _ hS hT h => ?_) _ _,
    v412880.ext (funext fun x => le_antisymm ((upper _).trans_eq (D.w417698 x)) ?_), upper⟩
  · rcases isEmpty_or_nonempty V with hV | hV
    · rw [G.w995867 S y fun v => isEmptyElim v, G.w995867 T y fun v => isEmptyElim v]
    rw [hG, hG]
    exact Real.log_le_log (hpos (w156992 S y) hS) (w245098 _ _ (h.push y))
  · by_cases hx : x.T = 0
    · exact (w736210 _ x hx).trans_le (v412880.v479103 _ x)
    show _ ≤ D.G * G.val (w156992 x.T (Sum.inl ∘ x.y))
    rw [hG, ← div_le_iff₀' D.w117586, Real.le_log_iff_exp_le (hpos (w156992 x.T (Sum.inl ∘ x.y)) hx)]
    exact hφ x hx

end w357961.w417094.v232698
