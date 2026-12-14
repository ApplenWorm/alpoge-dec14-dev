import P.M82316
import P.M33241
import P.M32220

namespace w439130.w902588.w984841

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem w871383 : w035091 := by
  intro hC hP hG w793207 L Ω F _ _ _ _ _ _ b S V hb hV
  have cl : ∀ i (l : L), V.v i (w220534 Ω l : F) ≤ 1 := fun i l => by rw [hV.ext]; exact hb.v159485 l
  have w290733 : ∀ i f, w549286 b (V.v i) f ↔ V.v i f ≤ 1 ∧ ∀ l : L, V.red i f ≠ algebraMap L (S.K i) l := fun i f => by
    rw [(hG L Ω F b hb _ f).1 (hV.ext i)]
    refine and_congr_right fun hf => forall_congr' fun l => not_congr ?_
    rw [← hV.w156057 _ _ (hV.w719955 hf (cl i l)), hV.w286203 hf (cl i l), hV.w369072, sub_eq_zero]
  have w858857 : ∀ i, w549286 b (V.v i) (V.z i) := fun i => (w290733 i _).2 ⟨(hV.frame i).1, fun l h => by
    have := (S.X i).hD
    rw [← (hV.frame i).2, h] at this
    simp at this⟩
  have ex : ∀ i, w024565 b (V.v i) := fun i => by
    have := (hC.w438562 Ω F _ ((hG L Ω F b hb _ _).2 (w858857 i)).2.2.1).1
    exact (w793207 L Ω F b hb _ _ (w858857 i)).2.2 inferInstance
  have scale : ∀ i a, a ≠ 0 → ∃ c : Ω, V.v i (c • a) = 1 := fun i a ha => by
    obtain ⟨c, hc⟩ := (ex i).2 a
    exact ⟨c⁻¹, by rw [hV.w098248, map_inv₀, ← hc, inv_mul_cancel₀ (by simpa using ha)]⟩
  have const : ∀ i (c : Ω) (l : L), b (c - algebraMap L Ω l) < 1 →
      V.red i (algebraMap Ω F c) = algebraMap L (S.K i) l := fun i c l h => hV.w692426 (hb.v159485 l) h
  have w398963 : ∀ i (c : Ω) (l : L) a, b (c - algebraMap L Ω l) < 1 → V.v i a ≤ 1 → V.red i (c • a) = l • V.red i a :=
    fun i c l a h ha => by
      rw [Algebra.smul_def, hV.w574632 _ _ _ (by rw [hV.ext]; exact hb.w105734 h) ha, const i c l h,
        Algebra.smul_def]
  have sl : ∀ (β : S.w931005) a (c : Ω), V.v β.1 (c • a) = 1 → V.v276258 Ω β a = β.2.v121985 (V.red β.1 (c • a)) := fun β a c h => by
    have h' := Classical.epsilon_spec (p := fun c : Ω => V.v β.1 (c • a) = 1) ⟨c, h⟩
    unfold w815563.v276258
    generalize Classical.epsilon (α := Ω) _ = e at h' ⊢
    have c0 : c ≠ 0 := by rintro rfl; simp at h
    have e1 : e • a = (e / c) • c • a := by rw [smul_smul, div_mul_cancel₀ _ c0]
    have h1 : b (e / c) = 1 := by rwa [e1, hV.w098248, h, mul_one] at h'
    obtain ⟨l, hl⟩ := hb.residue _ h1.le
    rw [e1, w398963 _ _ l _ hl h.le, Algebra.smul_def, β.2.w107207 hC.w633397 hC.w041664 ((hb.w548895 hl).1 h1)]
  refine ⟨ex, hV.w098248, scale, hV.w239868, hV.w668737, fun i a => hV.w241795, fun i a a' => hV.w286203,
    fun i a n h => hV.w297342 h n, fun i a => hV.w675989, fun i J s a h => (hV.w503447 s a h).1,
    fun i J s a h => (hV.w000182 s a h).1, const, w398963, fun i f p p' hf h => ?_, w290733, w858857, sl, fun β a a' ha ha' => ?_,
    fun β c hc => ?_⟩
  · have hp : ∀ n : ℕ, V.v i (f ^ n) ≤ 1 := fun n => by rw [map_pow]; exact pow_le_one₀ zero_le hf
    rw [aeval_eq_sum_range' (Nat.lt_succ_of_le (le_max_left p.natDegree p'.natDegree)),
      aeval_eq_sum_range' (Nat.lt_succ_of_le (le_max_right p.natDegree p'.natDegree)), (hV.w503447 _ _ fun n _ => by
        rw [hV.w098248]; exact mul_le_one' (hb.w105734   (h n)) (hp n)).1]
    exact Finset.sum_congr rfl fun n _ => by rw [w398963 _ _ _ _ (h n) (hp n), hV.w297342 hf]
  · obtain ⟨c, h⟩ := scale β.1 a ha
    obtain ⟨c', h'⟩ := scale β.1 a' ha'
    have e : (c * c') • (a * a') = c • a * c' • a' := (smul_mul_smul_comm c a c' a').symm
    rw [sl β _ (c * c') (by rw [e, map_mul, h, h', one_mul]), e, sl β a c h, sl β a' c' h', hV.w574632 _ _ _ h.le h'.le,
      hC.w633397 _ _ _ _ _ ((hV.w978195 h.le).1 h) ((hV.w978195 h'.le).1 h')]
  · have e : c⁻¹ • algebraMap Ω F c = 1 := by rw [Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hc, map_one]
    rw [sl β _ c⁻¹ (by simp [e]), e, hV.w668737, β.2.v976526 hC.w633397]

end w439130.w902588.w984841
