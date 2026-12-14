import P.M70914
import P.M13587

namespace w439130.w902588.v878938

open Module TensorProduct
open scoped NNReal Classical

theorem w394455 : w334995 := by
  intro hm hF hL L Ω F _ _ _ _ _ _ t ht hg X b S M hM a a' i v
  have hz : X.D (M.z v) ≠ 0 := (hm.vertex L Ω F t ht X b S M hM.pre v).2.2
  set w := (X.D (M.z v))⁻¹ with hw
  have hw0 : w ≠ 0 := inv_ne_zero hz
  have e : ∀ (n : ℤ) q, q / X.D (M.z v) ^ n = w ^ n * q := fun n q => by rw [hw, inv_zpow, div_eq_inv_mul]
  have w107538 : ∀ f, M.v v ((w • X.D) f) ≤ M.v v f :=
    hM.w107538 v ((w • X.D).restrictScalars ℤ) (fun c => by simp) (by simp [hw, hz])
  have w175443 : ∀ (j : ℕ) f, M.v v ((w • X.D)^[j] f) ≤ M.v v f := fun j f => by
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact Function.iterate_succ_apply' _ j f ▸ (w107538 _).trans ih
  refine ⟨fun s hs w573381 => ?_, fun I _ q q' hq hq' w573381 => w069638.2 fun j hj => ?_⟩
  · have hs' : (w ^ a) ⊗ₜ[Ω] (w ^ a') * s ∈ w903181 Ω {f | M.v v f ≤ 1} {f | M.v v f ≤ 1} :=
      w035175 (fun f hf => e a f ▸ hf) (fun f hf => e a' f ▸ hf) hs
    rw [w289150.w393737, e, zpow_add₀ hw0, zpow_add₀ hw0, zpow_natCast, ← (hL Ω F X.D w _ _ i s w573381).2]
    refine w564769 (p := fun s => M.v v (w656176 (w • X.D) i s) ≤ 1) (fun f hf q hq => ?_) (by simp)
      (fun s t hs ht => ?_) (fun s hs => ?_) hs'
    · rw [w406714, map_mul]
      exact mul_le_one' hf ((w175443 i q).trans hq)
    · rw [map_add]
      exact (Valuation.map_add _ _ _).trans (max_le hs ht)
    · rwa [map_neg, Valuation.map_neg]
  · have w673317 : ∀ (j : ℕ) f, M.v v f ≤ 1 → M.red v ((w • X.D)^[j] f) = (S.X v).D^[j] (M.red v f) := fun j f hf => by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih,
          ← (hF L Ω F t ht hg X b S M hM).1 v _ ((w175443 j f).trans hf), w289150.w785338, e, zpow_one]
        rfl
    have h0 := w069638.1 (hL Ω F X.D w (w ^ a) (w ^ a') i _ w573381).1 j hj
    simp only [Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, map_sum, w406714, ← e] at h0
    have h1 := congrArg (M.red v) h0
    rw [hM.tow398337.w239868, (hM.tow398337.w503447 _ _ fun l _ => ?_).1] at h1
    · rw [map_sum, ← h1]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [w406714, hM.w574632 _ _ _ (hq l) ((w175443 j _).trans (hq' l)), w673317 j _ (hq' l)]
      rfl
    · rw [map_mul]
      exact mul_le_one' (hq l) ((w175443 j _).trans (hq' l))

end w439130.w902588.v878938
