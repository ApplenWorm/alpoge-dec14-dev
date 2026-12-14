import P.M03869
import P.M73250

noncomputable section

namespace w439130.w893729.v084879

open Module w902588 IntermediateField
open scoped NNReal Classical Matrix

namespace w053579

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω}

theorem w946687 (k : w032377) (h : v696127 L t) {ι : Type} (p : ι → w267866 L t → Prop)
    (hp : ∀ i, w181039 (p i)) (s : Finset ι) : w181039 fun b => ∀ i ∈ s, p i b := by
  classical
  refine Finset.induction_on s ?_ ?_
  · exact ⟨1, one_ne_zero, fun _ _ i hi => by simp at hi⟩
  · intro a s _ ih
    obtain ⟨c, hc, hb⟩ := (k.w453110 h).both _ _ (hp a) ih
    refine ⟨c, hc, fun b hb1 i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    exacts [(hb b hb1).1, (hb b hb1).2 i hi]

theorem w441816 (k : w032377) [w030724 Ω F] (h : v696127 L t) (x : F)
    (hx : ∀ c, x ≠ algebraMap Ω F c) {ι : Type} [Fintype ι] (g : ι → F) :
    w181039 fun b : w267866 L t => ∀ i, ∀ w, w549286 b.1 w x → w (g i) ≤ 1 := by
  obtain ⟨c, hc, hb⟩ := w946687 k h (fun i b => ∀ w, w549286 b.1 w x → w (g i) ≤ 1)
    (fun i => k.w202365 L Ω F t h x (g i) hx) Finset.univ
  exact ⟨c, hc, fun b hb1 i => hb b hb1 i (Finset.mem_univ i)⟩

theorem w752925 (D : Derivation Ω F F) {r : ℕ} (a : Fin r → Ω) (e : Fin r → F) (n : ℕ) :
    (⇑D)^[n] (∑ j, a j • e j) = ∑ j, a j • (⇑D)^[n] (e j) := by
  have hp : (⇑D)^[n] = ⇑((D : F →ₗ[Ω] F) ^ n) := by rw [Module.End.coe_pow]; rfl
  rw [hp]
  simp [map_sum, map_smul]

theorem w283365 {b : Valuation Ω ℝ≥0} {w : Valuation F ℝ≥0} {x : F} (hg : w549286 b w x)
    (D : Derivation Ω F F) (hD : ∀ f, w (D f) ≤ w f) {r : ℕ} (e : Fin r → F)
    (w557112 : (Matrix.of fun i j : Fin r => (⇑D)^[i] (e j)).det ≠ 0) (he : ∀ j, w (e j) ≤ 1)
    (hinv : ∀ j k, w ((Matrix.of fun i j : Fin r => (⇑D)^[i] (e j))⁻¹ j k) ≤ 1) :
    w430315 b w e := by
  intro a
  have w453135 : ∀ n f, w ((⇑D)^[n] f) ≤ w f := by
    intro n
    induction n with
    | zero => intro f; exact le_rfl
    | succ n ih => intro f; rw [Function.iterate_succ_apply']; exact (hD _).trans (ih f)
  apply le_antisymm
  · apply Valuation.map_sum_le
    intro j _
    rw [Algebra.smul_def, map_mul, (hg (a j)).1]
    calc b (a j) * w (e j) ≤ b (a j) * 1 := mul_le_mul_right (he j) _
      _ = b (a j) := mul_one _
      _ ≤ _ := Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ j)
  · apply Finset.sup_le
    intro j _
    set M : Matrix (Fin r) (Fin r) F := Matrix.of fun i j : Fin r => (⇑D)^[i] (e j) with hM
    have hy : M *ᵥ (fun j => algebraMap Ω F (a j)) =
        fun i : Fin r => (⇑D)^[i] (∑ j, a j • e j) := by
      funext i
      rw [w752925]
      simp [M, Matrix.mulVec, dotProduct, Algebra.smul_def, mul_comm]
    have hc : (fun j => algebraMap Ω F (a j)) =
        M⁻¹ *ᵥ (fun i : Fin r => (⇑D)^[i] (∑ j, a j • e j)) := by
      rw [← hy, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr w557112),
        Matrix.one_mulVec]
    have hj : algebraMap Ω F (a j) = _ := congrFun hc j
    rw [← (hg (a j)).1, hj]
    simp only [Matrix.mulVec, dotProduct]
    apply Valuation.map_sum_le
    intro k _
    rw [map_mul]
    calc w (M⁻¹ j k) * w ((⇑D)^[k] (∑ j, a j • e j)) ≤ 1 * w (∑ j, a j • e j) :=
          mul_le_mul' (hinv j k) (w453135 k _)
      _ = w (∑ j, a j • e j) := one_mul _

end w053579

theorem w053579 : w076377 := by
  intro k L Ω F _ _ _ _ _ _ t h x r e hx he
  obtain ⟨D, hD⟩ := k.w482450.w348956 Ω F x hx
  have w557112 : (Matrix.of fun i j : Fin r => (⇑D)^[i] (e j)).det ≠ 0 :=
    k.w616948 Ω F ⟨x, D, hD⟩ r e he
  obtain ⟨c, hc, hb⟩ := (k.w453110 h).both _ _ (w053579.w441816 k h x hx e)
    (w053579.w441816 k h x hx
      fun p : Fin r × Fin r => (Matrix.of fun i j : Fin r => (⇑D)^[i] (e j))⁻¹ p.1 p.2)
  refine ⟨c, hc, fun b hb1 w hw => ?_⟩
  obtain ⟨-, hcon, -⟩ := k.w290733 L Ω F t h b w x hw
  have hD' : ∀ f, w (D f) ≤ w f :=
    hcon (D.restrictScalars ℤ) (fun c => by simp) (by simp [hD])
  exact w053579.w283365 hw D hD' e w557112 (fun j => (hb b hb1).1 j w hw)
    (fun j k => (hb b hb1).2 (j, k) w hw)

end w439130.w893729.v084879
