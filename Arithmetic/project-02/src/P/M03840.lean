import P.M70914
import P.M13587

namespace w439130.w902588.v878938

open Module TensorProduct
open scoped NNReal Classical

theorem w768242 : w610104 := by
  intro cl hK w886360 hL k F _ _ _ _ X i s hs
  have hM := cl.w633397
  have hloc := (hK k F X).1
  have first : ∀ (P : w877358 k F) (e e' : ℤ), s ∈ box (v807956 P e) (v807956 P e') →
      P.v494659 (e + e' - i * X.K P) (w656176 X.D i s) := by
    intro P e e' w046396
    obtain ⟨z, hz⟩ := cl.w477299 k F P
    have w333658 : z ≠ 0 := fun h => by
      rw [h, w877358.v511322] at hz
      exact zero_ne_one hz
    obtain ⟨hDz, hKP⟩ := X.w992032 cl.w041664 cl.w348956 cl.w302471 cl.w381394 P hz
    obtain ⟨w573381, heq⟩ := hL k F X.D (X.D z)⁻¹ (z ^ (-e)) (z ^ (-e')) i s hs
    have w462571 : ∀ n : ℤ, P.v494659 (-n) (z ^ (-n)) := fun n => Or.inr (by rw [P.w674486 hM w333658, hz]; simp)
    have w223934 : ((z ^ (-e)) ⊗ₜ[k] (z ^ (-e'))) * s ∈ box (v807956 P 0) (v807956 P 0) := by
      refine w580702 (fun f hf => ?_) (fun f hf => ?_) w046396
      · rw [hloc] at hf ⊢
        simpa using P.w058150 hM (w462571 e) hf
      · rw [hloc] at hf ⊢
        simpa using P.w058150 hM (w462571 e') hf
    have hreg : P.v494659 0 (w656176 ((X.D z)⁻¹ • X.D) i (((z ^ (-e)) ⊗ₜ[k] (z ^ (-e'))) * s)) := by
      refine w866021 (p := fun t => P.v494659 0 (w656176 ((X.D z)⁻¹ • X.D) i t)) (fun f hf g hg => ?_)
        (fun a b ha hb => ?_) w223934
      · rw [w406714]
        rw [hloc] at hf hg
        simpa using P.w058150 hM hf (((w886360 k F X P z hz).2 g hg).1 i)
      · rw [map_add]
        exact cl.w252861 k F P 0 _ _ ha hb
    rw [heq] at hreg
    by_cases hg0 : w656176 X.D i s = 0
    · rw [hg0]
      exact P.w919951 _
    · refine Or.inr ?_
      have hw0 : (X.D z)⁻¹ ≠ 0 := inv_ne_zero hDz
      have h2 : z ^ (-e) * z ^ (-e') ≠ 0 := mul_ne_zero (zpow_ne_zero _ w333658) (zpow_ne_zero _ w333658)
      have h3 : z ^ (-e) * z ^ (-e') * (X.D z)⁻¹ ^ i ≠ 0 := mul_ne_zero h2 (pow_ne_zero _ hw0)
      have w728137 := (P.w428718 (mul_ne_zero h3 hg0)).1 hreg
      rw [hM k F P _ _ h3 hg0, hM k F P _ _ h2 (pow_ne_zero _ hw0),
        hM k F P _ _ (zpow_ne_zero _ w333658) (zpow_ne_zero _ w333658), P.w674486 hM w333658, P.w674486 hM w333658,
        P.v182947 hM hw0, P.w926864 hM hDz, hz] at w728137
      rw [hKP]
      linarith
  refine ⟨first, fun E E' w046396 => ?_⟩
  rw [cl.w335429]
  intro P
  have hLE := ((hK k F X).2 E).1
  have w720541 := ((hK k F X).2 E').1
  have hb : s ∈ box (v807956 P (-E P)) (v807956 P (-E' P)) :=
    w570544 (by rw [hLE]; exact iInf_le _ P) (by rw [w720541]; exact iInf_le _ P) w046396
  refine P.w826404 (le_of_eq ?_) (first P _ _ hb)
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  ring

end w439130.w902588.v878938
