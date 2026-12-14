import P.M70914
import P.M13587

namespace w439130.w902588.v878938

open Module TensorProduct
open scoped NNReal Classical

theorem w109471 : w771425 := by
  intro hC hD hK k F _ _ _ _ X hg Q Δ hΔ n
  obtain ⟨hz, -⟩ := ((hK k F X hg Q).2 Δ hΔ.1).2
  set z := Q.Y.x - algebraMap Q.Φ Q.G (Δ.val Q.Y.x) with w080598
  have hDz : Q.Y.D z = 1 := by
    rw [w080598, map_sub, Q.Y.hD, Derivation.map_algebraMap, sub_zero]
  have hlast := (hD Q.Φ Q.G Q.Y Δ z hz).2
  rw [hDz, inv_one, one_smul] at hlast
  have iter : ∀ {α : Type} (s : Finset α) (c : α → Q.Φ) (q : α → F) (m : ℕ),
      (⇑Q.Y.D)^[m] (∑ l ∈ s, c l • Q.j (q l)) = ∑ l ∈ s, c l • Q.j ((⇑X.D)^[m] (q l)) := by
    intro α s c q m
    induction m with
    | zero => simp
    | succ m ih =>
      simp only [Function.iterate_succ_apply', ih, map_sum, Derivation.map_smul, Q.frame.2]
  have w107972 : ∀ {α : Type} (s : Finset α) (c : α → Q.Φ) (q : α → F),
      Δ.v494659 0 (∑ l ∈ s, c l • Q.j (q l)) ∧ Δ.val (∑ l ∈ s, c l • Q.j (q l)) = ∑ l ∈ s, c l * Q.i (q l) := by
    intro α s c q
    refine ⟨Δ.w479887 hC.w252861 s 0 _ fun l _ => ?_, ?_⟩
    · rw [Algebra.smul_def]
      simpa using Δ.w058150 hC.w633397 (Δ.w133803 hC.w041664 (c l)) (hΔ.1 (q l))
    · apply Δ.v994837 hC.w633397 hC.w252861 hC.w041664 hC.w701526
      have e1 : ∑ l ∈ s, c l • Q.j (q l) - algebraMap Q.Φ Q.G (∑ l ∈ s, c l * Q.i (q l)) =
          ∑ l ∈ s, algebraMap Q.Φ Q.G (c l) * (Q.j (q l) - algebraMap Q.Φ Q.G (Q.i (q l))) := by
        simp only [Algebra.smul_def, map_sum, map_mul, mul_sub, Finset.sum_sub_distrib]
      rw [e1]
      refine Δ.w479887 hC.w252861 s 1 _ fun l _ => ?_
      have h1 := Δ.w086193 hC.w701526 (hΔ.1 (q l))
      rw [hΔ.2 (q l)] at h1
      simpa using Δ.w058150 hC.w633397 (Δ.w133803 hC.w041664 (c l)) h1
  have key : ∀ {α : Type} (s : Finset α) (c : α → Q.Φ) (q : α → F),
      Δ.v494659 n (∑ l ∈ s, c l • Q.j (q l)) ↔ ∀ m < n, ∑ l ∈ s, c l * Q.i ((⇑X.D)^[m] (q l)) = 0 := by
    intro α s c q
    rw [(hlast _ (w107972 s c q).1).2 n]
    refine forall_congr' fun m => imp_congr_right fun _ => ?_
    rw [iter, (w107972 s c (fun l => (⇑X.D)^[m] (q l))).2]
  refine ⟨fun s => ?_, fun r c q => key Finset.univ c q⟩
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset s
  have hι : Q.ι (S.sum fun x => x.1 ⊗ₜ[k] x.2) = ∑ x ∈ S, Q.i x.1 • Q.j x.2 := by
    simp only [map_sum, v398232.w457691, Algebra.smul_def]
  rw [w069638, hι, key S (fun x => Q.i x.1) Prod.snd]
  refine forall_congr' fun m => imp_congr_right fun _ => ?_
  have e2 : Q.i (w656176 X.D m (S.sum fun x => x.1 ⊗ₜ[k] x.2)) = ∑ x ∈ S, Q.i x.1 * Q.i ((⇑X.D)^[m] x.2) := by
    simp only [map_sum, w406714, map_mul]
  rw [← e2]
  exact ⟨fun h => by rw [h, map_zero], fun h => (map_eq_zero_iff Q.i.toRingHom Q.i.toRingHom.injective).1 h⟩

end w439130.w902588.v878938
