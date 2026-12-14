import P.M89658
import P.M40766
import P.M77512

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w357961.w080701
open w439130.E (v936915 w931289 w932892 w060389)

namespace w508206

private theorem w057490 {A : v166225} {n : ℕ} (S : v501792 A n) {σ : Type} [Fintype σ]
    [DecidableEq σ] (a : σ × Fin n → ℝ≥0) :
    w113447 S (w272303 a a) 0 = √2 * w113447 S a 0 := by
  unfold w113447 w915440
  rw [← Real.sqrt_mul (by norm_num)]
  congr 1
  simp [Fintype.sum_prod_type, Fintype.sum_sum_type, w272303, v376252]
  ring

end w508206

theorem w504229 : w518033 := by
  intro w411657 transfer w929565 w499570 w223887 A n K hK 𝒜 σ _ _ _ _ Z z w a y e i c w512847 hy hc
  obtain ⟨w286635, hrep⟩ := hy
  obtain ⟨-, -, -, -, -, -, -, w021920, w355389, -, -, -, w566207, -⟩ := w439130.E.w730737
  choose I hI using w512847.1
  obtain ⟨V, I', hdisj, hV⟩ := w021920 (Finset.univ.biUnion I) z
  have w651147 : w931289 (Sum.elim Z V) (Sum.elim z z) 0 := by
    have h := w355389 Z z 0 0 V (fun _ _ => 0) z (fun _ => 0) (Finset.univ.biUnion I) I' hV hdisj
      (fun _ => (dependsOn_const (0 : ℤ)).mono (Set.empty_subset _))
      (fun α => (hI α).mono
        (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem I (Finset.mem_univ α))))
      w512847 (fun _ => le_rfl) (by simp [v780494])
    simpa using h
  have w532732 : ∀ β, Loc (V β) := fun β => w651147.1 (.inr β)
  obtain ⟨g, hoff⟩ := w566207 Z V 0 w512847.1 w532732 (by rw [hV.2]; exact w512847.2)
  have hQ : c ≤ K.Q ^ 200 := by
    have w264636 : K.Q ^ 60 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by linarith [hK.w118401]) (by norm_num)
    omega
  have w727006 := w223887 K hK
  have w208385 : K.w143539 c (g • y) := (w727006.mv g y w286635.1).2.2.1 c w286635
  have ht := transfer K.S y (g • y) (w727006.low c y w286635 hQ) (w727006.low c (g • y) w208385 hQ)
  refine ⟨g, V, w651147, ⟨?_, ?_⟩, w508206.w057490 K.S a⟩
  · have h := w727006.box c c y (g • y) w286635 w208385 (by omega)
    rwa [show c + c + 1 = 2 * c + 1 by omega] at h
  · refine (w411657 K.S).mono ((w411657 K.S).and hrep ht.2.2) ?_ ?_
    · push_cast
      nlinarith [hK.w209095, hK.w837146]
    · rintro P hP ⟨hR, -, hd, -⟩
      have hR' : K.S.w557519 P V w a (g • y) e (i * K.π) := by
        simpa using (w929565 K.S P Z w a y e (i * K.π) hP hR).carry V id w g 0 w512847.1 hoff
          ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
      have hb := w499570 K.S P Z V w w a a y (g • y) e e (i * K.π) K.S.v159054 hP w512847.1 w532732 hR hR' hd
      exact ⟨hb.1, fun E hE => (hb.2 E hE).trans (by linarith [hK.w326564])⟩

end w439130.w906888.w682013.v992012
