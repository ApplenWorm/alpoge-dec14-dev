import P.M97857
import P.M04593

noncomputable section

namespace w439130.w893729.v999155

open Module w902588 IntermediateField v425721 v234420 Filter w848704 Val
open scoped Classical NNReal

theorem w423025 : w152138 := by
  intro w344057 sp w613781 en w130284 w807418 I U' k₀ _ _ _ φ κ _ a hφ halg U F₀ K _ _ _ _ _ _ Φ X₀ X g n₀ n₁ N L z s b e hU hl hX hf
  subst hU
  obtain ⟨σ, hσ⟩ := sp.w683356 _ _ k₀ F₀ w687479 _ _ _ hl
  obtain ⟨M, Q, hQ⟩ := en k₀ F₀ X₀ s b hf.branch L
  obtain ⟨C, hC⟩ := w344057.clear I U k₀ φ κ a hφ halg ⊤ _ ((w344057.mon k₀ ⊤).prod ℕ (v673867 n₀ n₁) _ fun w _ =>
    (w344057.mat k₀ (Fin M) ⊤ _ (fun τ => (w479701 Q (e w)).map τ.φ) _ (fun i j => (w344057.alg k₀ ⊤).atom _ trivial)
      ((w130284 k₀ ⊤).1 s M w b (fun j => (Q j).val X₀.x) (fun _ => trivial) fun _ => trivial)).2.1)
  refine ⟨C, ?_⟩
  filter_upwards [hC, w807418 _ _ k₀ F₀ w687479 _ _ _ hl X₀ X σ hX hσ g n₀ n₁ N L z s b e hf, w436134 sp hl hσ hX hQ,
    w574793 hσ hX Q, (eventually_all_finset (v673867 n₀ n₁)).mpr fun w _ => w019365 hσ Q (e w)]
    with i h1 h2 h3 h4 h5 F _ _ _ hF
  obtain ⟨m, m1, w066881, w894543⟩ := h1 F hF
  refine ⟨m, m1, w066881, fun v w573381 hu w hw => ⟨(h2.basis w hw).1.2, fun c => ?_⟩⟩
  have w857491 (w : ℕ) (hw : w ∈ v673867 n₀ n₁) := w613781 w687479 (K i) (X i) s _ h2.branch L w M _ _ _
    (by have := w073174 hf.low.2.1 hf.low.2.2 hw; omega)
    (h2.w253013.1.mono (w073174 hf.low.2.1 hf.low.2.2 hw).2) h3 (v359387.v509008 (h2.basis w hw).1)
  simp only [h4] at w857491
  have pos (w : ℕ) (hw : w ∈ v673867 n₀ n₁) (j) :
      0 < wt v (fun j => φ i (b j)) (fun j => φ i ((Q j).val X₀.x)) w j := by
    obtain ⟨c, h, h'⟩ := ((w857491 w hw).2.2 v).1 j
    exact h' ▸ v.pos h
  have hm : 0 < v m := v.pos (Nat.cast_ne_zero.mpr m1)
  have one (w : ℕ) (hw : w ∈ v673867 n₀ n₁) :=
    ((w344057.w581994 w687479 (Fin M) _ ((w479701 Q (e w)).map (φ i))).2 v _ fun j => (pos w hw j).le).2.2
  have le : v887172 v ((w479701 Q (e w)).map (φ i)) (wt v (fun j => φ i (b j)) (fun j => φ i ((Q j).val X₀.x)) w) ≤
      Real.exp (-Real.log (v m)) := by
    rw [Real.exp_neg, Real.exp_log hm, ← one_div, le_div_iff₀' hm]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hm.le) (w894543 v w573381)
    rw [← Finset.mul_prod_erase _ _ hw]
    exact le_mul_of_one_le_right (zero_le_one.trans (one w hw).1)
      (Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun w' hw' =>
        (one w' (Finset.mem_of_mem_erase hw')).1)
  obtain ⟨p1, -, p2⟩ := w857491 w hw
  rw [h5 w hw] at p1 p2
  obtain ⟨d1, d2⟩ := (w344057.w316019 w687479 (Fin M) _ v _ _ w573381 fun j => ((p2 v).1 j).imp fun _ h => h.2).1
    ((one w hw).2.2 (p1 (h2.basis w hw).1.1) (pos w hw)) c
  rw [(p2 v).2 w573381 hu c]
  exact ⟨d1.trans (mul_le_mul_of_nonneg_right le (Real.iSup_nonneg fun j => mul_nonneg (v.nonneg _) (pos w hw j).le)),
    d2.trans (mul_le_mul_of_nonneg_right le (Real.iSup_nonneg fun j => v.nonneg _))⟩

end w439130.w893729.v999155
