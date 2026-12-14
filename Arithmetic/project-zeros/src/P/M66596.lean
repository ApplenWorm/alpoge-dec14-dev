module

public import P.M60441
public import P.M08298
import P.M95385
import P.M62551
import P.M74183
import P.M81169

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w470689

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

theorem w767239 (w : w883580.w178017) {σ : Type} [Fintype σ] [DecidableEq σ] (r : ℕ) (hr : 1 ≤ r) {q' : ℕ} [NeZero q']
    (F : σ → Fin (r + 1) → w889322 w (ZMod q')) :
    w623087 (w889322.smul (10 * r : ℝ≥0)⁻¹ (v663963 (v173046.w919121 fun _ : σ × Fin (r + 1) => q')
        (v477383.w546029 (v173046.w919121 fun _ : σ × Fin (r + 1) => q'))
        (w889322.v361912 fun φ => w889322.smul (10 * r : ℝ≥0) (w889322.v361912 fun β : Unit × Fin (r + 1) => F φ β.2))))
      (w889322.v361912 fun α : σ × Fin (r + 1) => F α.1 α.2) 0 := by
  classical
  intro X hX
  have hc : (10 * r : ℝ≥0) ≠ 0 :=
    mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (by omega))
  have w673609 := (w834876 (E := fun α o => X o α)).1 hX
  have hN : ∀ α : σ × Fin (r + 1), w521195 ((F α.1 α.2).Y fun o => X o α) ∧
      v050344 (fun o => X o α) ((F α.1 α.2).Y fun o => X o α) := fun α =>
    ⟨w755866 w.A.prod ((F α.1 α.2).mean _ (w673609.1 α)), (F α.1 α.2).fix _ (w673609.1 α)⟩
  obtain ⟨K, hK, w691230, -⟩ := w525773 w673609.2 hN
  show dist ((10 * r : ℝ≥0)⁻¹ • w381257 Finset.univ fun φ : σ => (10 * r : ℝ≥0) •
      w381257 Finset.univ fun β : Unit × Fin (r + 1) => (F φ β.2).Y fun o => X o (φ, β.2))
    (w381257 Finset.univ fun α : σ × Fin (r + 1) => (F α.1 α.2).Y fun o => X o α) ≤ 0
  have e1 : (w381257 Finset.univ fun φ : σ => (10 * r : ℝ≥0) •
      w381257 Finset.univ fun β : Unit × Fin (r + 1) => (F φ β.2).Y fun o => X o (φ, β.2)) =
      (10 * r : ℝ≥0) • w381257 Finset.univ fun φ : σ =>
        w381257 Finset.univ fun β : Unit × Fin (r + 1) => (F φ β.2).Y fun o => X o (φ, β.2) :=
    (w368836.w024786 _ _ _).symm
  have hs := w920300.v850939.w987104.w139326 hK (σ := fun _ : σ => Unit × Fin (r + 1))
    (fun k => (F k.1 k.2.2).Y fun o => X o (k.1, k.2.2)) (fun k => w691230 (k.1, k.2.2))
  let e : (Σ _ : σ, Unit × Fin (r + 1)) ≃ σ × Fin (r + 1) :=
    { toFun := fun k => (k.1, k.2.2)
      invFun := fun a => ⟨a.1, ((), a.2)⟩
      left_inv := fun ⟨_, ⟨⟨⟩, _⟩⟩ => rfl
      right_inv := fun _ => rfl }
  have e2 : (w381257 Finset.univ fun α : σ × Fin (r + 1) => (F α.1 α.2).Y fun o => X o α) =
      w381257 Finset.univ fun k : (Σ _ : σ, Unit × Fin (r + 1)) => (F k.1 k.2.2).Y fun o => X o (k.1, k.2.2) := by
    rw [← Finset.map_univ_equiv e, w368836.w200271 hK e.toEmbedding (fun i _ => w691230 _)]
    rfl
  rw [e1, smul_smul, inv_mul_cancel₀ hc, one_smul, e2, hs, dist_self]

end w920300.v599355.w470689
