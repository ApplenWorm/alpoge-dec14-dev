import P.M46347
import P.M69164

noncomputable section

namespace w439130.w893729.v999155.w386538

open Module w902588 IntermediateField v425721 v234420 Filter w848704 Val
open scoped Classical NNReal

theorem w495957 (w794211 : w073076) (w654577 : v425721.v602443) (w613781 : v819083) (co : v388836) : w216880 := by
  intro S k K _ _ _ _ D hD v w573381 h1 ν n
  obtain ⟨c1, c2, w915672⟩ := co S k K D hD v w573381 ν n
  choose ξ hξ using (w794211 k K D.X S.s D.b hD.branch).1
  obtain ⟨m1, w066881, w894543, w258653, w743280⟩ := w622321 S.n₀ S.n₁
  have bas := (hD.cell ν).2.2
  let d (w : ℕ) : ℝ := v887172 v (w479701 D.Q (D.G ν w)) (wt v D.b D.v952775.ξ w)
  have key (w) (hw : w ∈ v673867 S.n₀ S.n₁) : 1 ≤ d w ∧ (∀ δ, d w ≤ Real.exp δ → w623087 v D.X D.b w (D.G ν w) δ) ∧
      (w623087 v D.X D.b w (D.G ν w) 0 → d w = 1) := by
    obtain ⟨w247127, w187560⟩ := w073174 hD.low.2.1 hD.low.2.2.1 hw
    obtain ⟨p1, -, p2⟩ := w613781 k K D.X S.s D.b hD.branch S.L w S.M D.Q _ (D.G ν w) (by omega) (hD.w253013.1.mono w187560)
      hD.w623496.1 (v359387.v509008 (bas w hw))
    obtain ⟨p2, w042049⟩ := p2 v
    replace w042049 := w042049 w573381 h1
    have pos (j) : 0 < wt v D.b D.v952775.ξ w j := (p2 j).elim fun c h => (v.pos h.1).trans_eq h.2.symm
    obtain ⟨-, -, r1, -, r2⟩ := (w654577.w581994 k _ _ (w479701 D.Q (D.G ν w))).2 v _ fun j => (pos j).le
    obtain ⟨d1, d2⟩ := w654577.w316019 k _ _ v (w479701 D.Q (D.G ν w)) (wt v D.b D.v952775.ξ w) w573381 fun j => (p2 j).imp fun _ h => h.2
    refine ⟨r1, fun δ h => ⟨(bas w hw).2, fun a => ?_⟩, fun h => (d2 fun a => ?_).2⟩
    · obtain ⟨a1, a2⟩ := d1 (r2 (p1 (bas w hw).1) pos) a
      rw [w042049]
      exact ⟨a1.trans (mul_le_mul_of_nonneg_right h (Real.iSup_nonneg fun j => mul_nonneg (v.nonneg _) (pos j).le)),
        a2.trans (mul_le_mul_of_nonneg_right h (Real.iSup_nonneg fun j => v.nonneg _))⟩
    · have := h.2 a
      rw [w042049, Real.exp_zero, one_mul, one_mul] at this
      exact le_antisymm this.2 this.1
  have e : (D.v382616 ν).delta v (wt v D.b D.v952775.ξ) =
    Real.log (d 2 * d S.n₀ * d S.n₁ * d (2 * S.n₀ + S.n₁ - 1) * d (2 * S.n₀ + S.n₁ + 1)) := rfl
  have op (t : ℝ) (ht : 0 ≤ t) : (∀ η ∈ v737671 v D.X S.n₀ S.n₁ (D.G ν) (D.q ν) n, ∀ a, v (v908891 D.X D.b (D.u a) η) ≤ t) ↔
      ∀ a, w955998 v ((D.v382616 ν).w722740 n) ((D.v382616 ν).w676237 v n) ((D.v382616 ν).p a) ≤ t := by
    have lin (a) (c : Fin (dim S.g 2) → k) : v908891 D.X D.b (D.u a) (∑ i, c i • D.G ν 2 i) = ∑ i, c i * (D.v382616 ν).p a i := by
      rw [← hξ _ _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (v359387.v509008 (bas 2 m1) i)), map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hξ _ _ (v359387.v509008 (bas 2 m1) i)]; rfl
    have o := (w654577.w750514 k _ _ v _ _ w573381 c1).2 c2
    refine ⟨fun h a => (o _ t ht).mp fun c hc => lin a c ▸ h _ ((w915672 _).mpr ⟨c, hc, rfl⟩) a, fun h η hη a => ?_⟩
    obtain ⟨c, hc, rfl⟩ := (w915672 η).mp hη
    exact lin a c ▸ (o _ t ht).mpr (h a) c hc
  have w456038 := (key _ m1).1
  have w475049 := (key _ w066881).1
  have w303567 := (key _ w894543).1
  have w824431 := (key _ w258653).1
  have w353047 := (key _ w743280).1
  have w803773 {a₁ a₂ a₃ a₄ a₅ : ℝ} (h₁ : 1 ≤ a₁) (h₂ : 1 ≤ a₂) (h₃ : 1 ≤ a₃) (h₄ : 1 ≤ a₄) (h₅ : 1 ≤ a₅) :
      a₁ ≤ a₁ * (a₂ * a₃ * (a₄ * a₅)) := le_mul_of_one_le_right (by linarith)
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h₂ h₃) (one_le_mul_of_one_le_of_one_le h₄ h₅))
  have t0 : (0 : ℝ) < max 1 (⨆ a, w955998 v ((D.v382616 ν).w722740 n) ((D.v382616 ν).w676237 v n) ((D.v382616 ν).p a)) :=
    lt_max_of_lt_left one_pos
  refine ⟨e ▸ Real.log_nonneg (by linarith [w803773 w456038 w475049 w303567 w824431 w353047]), Real.log_nonneg (le_max_left _ _),
    fun δ hδ => ⟨(hD.cell ν).1, fun w hw => (key w hw).2.1 _ (le_trans ?_ (Real.exp_le_exp.mpr hδ)),
    (op _ (Real.exp_pos _).le).mpr fun a => ?_⟩, fun θ hθ h => ⟨?_, ?_⟩⟩
  · rw [e, Real.exp_log (by positivity)]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    exacts [by linarith [w803773 w456038 w475049 w303567 w824431 w353047], by linarith [w803773 w475049 w456038 w303567 w824431 w353047], by linarith [w803773 w303567 w475049 w456038 w824431 w353047],
      by linarith [w803773 w824431 w475049 w303567 w456038 w353047], by linarith [w803773 w353047 w475049 w303567 w824431 w456038]]
  · rw [v476208.v384309, Real.exp_log t0]
    exact le_max_of_le_right (le_ciSup_of_le (Finite.bddAbove_range _) a le_rfl)
  · rw [e, (key _ m1).2.2 (h.w305471 _ m1), (key _ w066881).2.2 (h.w305471 _ w066881), (key _ w894543).2.2 (h.w305471 _ w894543),
      (key _ w258653).2.2 (h.w305471 _ w258653), (key _ w743280).2.2 (h.w305471 _ w743280)]
    simp
  · rw [v476208.v384309, Real.log_le_iff_le_exp t0]
    exact max_le (Real.one_le_exp hθ) (Real.iSup_le ((op _ (Real.exp_pos _).le).mp h.op) (Real.exp_pos _).le)

end w439130.w893729.v999155.w386538
