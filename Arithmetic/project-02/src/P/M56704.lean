import P.M69164

noncomputable section

namespace w439130.w893729.v999155

open Module w902588 IntermediateField v425721 v234420 Filter w848704 Val
open scoped Classical NNReal

theorem w678756 : w301770 := by
  intro cl or k K _ _ _ _ X s b hb w φ hφ
  obtain ⟨-, -, -, -, ho⟩ := or k K X s b hb
  rw [w943420 cl] at hφ
  refine ⟨fun w' ψ hψ => ?_, fun ψ hψ => ?_, fun y hy => ?_, fun y hy hc => ?_⟩
  · rw [w943420 cl] at hψ ⊢
    intro y
    convert y.w058150 cl.w633397 (hφ y) (hψ y) using 1
    push_cast
    ring
  · rw [w943420 cl] at hψ ⊢
    intro y
    obtain ⟨h1, h2⟩ := X.w992032 cl.w041664 cl.w348956 cl.w302471 cl.w381394 y (y.w768506 cl.w477299)
    generalize X.D y.v901826 = θ at h1 h2
    have h3 : y.v494659 (X.K y) θ⁻¹ := .inr (by rw [y.w926864 cl.w633397 h1, h2])
    have h4 : y.v494659 (-X.K y) θ := .inr (by rw [h2, neg_neg])
    have h5 (a) (h : y.v494659 (-(w * X.K y)) a) : ∃ f, y.v494659 0 f ∧ a = f * θ ^ w :=
      ⟨a * θ⁻¹ ^ w, by simpa using y.w058150 cl.w633397 h (w981926 cl h3 w), by simp [h1]⟩
    obtain ⟨f, hf, rfl⟩ := h5 φ (hφ y)
    obtain ⟨f', hf', rfl⟩ := h5 ψ (hψ y)
    have e : f * θ ^ w * X.D (f' * θ ^ w) - f' * θ ^ w * X.D (f * θ ^ w) = θ ^ (2 * w) * (f * X.D f' - f' * X.D f) := by
      simp only [X.D.leibniz, smul_eq_mul]
      ring
    rw [e]
    convert y.w058150 cl.w633397 (w981926 cl h4 (2 * w)) (y.w305260 cl.w633397 cl.w252861
      (y.w058150 cl.w633397 hf (w404452 cl X hf')) (y.w058150 cl.w633397 hf' (w404452 cl X hf))) using 1
    push_cast
    ring
  · obtain ⟨-, -, h1, h2, -⟩ := (ho y).2 _ (cl.w701526 k K y _ hy)
    have h3 : y.v494659 (X.K y) (v809484 X b) := by
      by_cases hc : y.val X.x ∈ Set.range b
      · obtain ⟨i, hi⟩ := hc
        rw [v809484, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← add_zero (X.K y)]
        exact y.w058150 cl.w633397 (.inr (by rw [h1, hi]; omega))
          (v753664.v227210 cl _ fun j _ => v753664.v121055 cl ⟨hy, rfl⟩ (.const cl (b j))).1
      · rw [h2 hc]
        exact (v753664.v809484 cl ⟨hy, rfl⟩ b).1
    simpa using y.w058150 cl.w633397 (hφ y) (w981926 cl h3 w)
  · have h1 := ((ho y).2 _ (cl.w701526 k K y _ hy)).2.2.2.1 hc
    have h2 : y.v494659 0 φ := by simpa [h1] using hφ y
    exact ⟨h2, by simpa [h1] using w404452 cl X h2⟩

end w439130.w893729.v999155
