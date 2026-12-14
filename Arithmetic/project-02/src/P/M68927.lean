import P.M70914
import P.M13587

namespace w439130.w902588.v878938

open Module TensorProduct
open scoped NNReal Classical

theorem w376226 : w903375 := by
  intro hC hD w626069 hK w105040 k F _ _ _ _ X hg Q Δ hΔ
  have w279884 : ∀ P' : w877358 Q.Φ Q.G, ∀ a a' A, Q.w632332 a a' A →
      A (Q.Y.x - algebraMap Q.Φ Q.G (P'.val Q.Y.x)) =
        Q.j (a X.x) - algebraMap Q.Φ Q.G (a' (P'.val (Q.j X.x))) := by
    intro P' a a' A hB
    rw [map_sub, hB.1, Q.frame.1, hB.2.2]
  have keep : ∀ P' : w877358 Q.Φ Q.G, Q.w345138 P' → ∀ a a' A, Q.w632332 a a' A →
      P'.v494659 1 (A (Q.Y.x - algebraMap Q.Φ Q.G (P'.val Q.Y.x))) → ∀ n g, P'.v494659 n g → P'.v494659 n (A g) := by
    intro P' hm a a' A hB h1 n g hg'
    have hz := ((hK k F X hg Q).2 P' hm).2.1
    have := ((hD Q.Φ Q.G Q.Y P' _ hz).1 a' A hB.1).1 1 le_rfl h1 n g hg'
    simpa using this
  refine ⟨fun a a' A hB n f hf => keep Δ hΔ.1 a a' A hB ?_ n f hf, ?_⟩
  · rw [w279884 Δ a a' A hB, hΔ.2, hB.2.1, ← hΔ.2]
    exact Δ.w086193 hC.w701526 (hΔ.1 _)
  · intro P' hm w713276
    obtain ⟨-, hz, -, θ, hθ⟩ := (hK k F X hg Q).2 P' hm
    have w368208 : Q.i ≠ θ := by
      intro h
      apply w713276
      have hP : Q.v976404 P' := ⟨hm, fun f => by rw [← hθ f, ← h]⟩
      exact (w105040 k F X hg Q).unique hP hΔ
    obtain ⟨y, hy⟩ := w626069 k F X Q.Φ Q.i θ Q.w363672 w368208
    refine ⟨y, fun d a a' A hS hB f hf => ?_⟩
    have hn1 : ¬ P'.v494659 1 (A (Q.Y.x - algebraMap Q.Φ Q.G (P'.val Q.Y.x))) := by
      intro h1
      apply hy d a a' hS hB.2.1
      intro f
      have hk := keep P' hm a a' A hB h1 1 _ (P'.w086193 hC.w701526 (hm f))
      rw [map_sub, hB.1, hB.2.2] at hk
      have h2 := P'.w086193 hC.w701526 (hm (a f))
      have h3 := P'.w305260 hC.w633397 hC.w252861 h2 hk
      have e : Q.j (a f) - algebraMap Q.Φ Q.G (P'.val (Q.j (a f))) -
          (Q.j (a f) - algebraMap Q.Φ Q.G (a' (P'.val (Q.j f)))) =
          algebraMap Q.Φ Q.G (a' (P'.val (Q.j f)) - P'.val (Q.j (a f))) := by
        rw [map_sub]; ring
      rw [e] at h3
      have := P'.w493646 hC.w041664 h3
      rw [hθ, hθ]
      exact sub_eq_zero.1 this
    have w720132 : P'.v494659 0 (A (Q.Y.x - algebraMap Q.Φ Q.G (P'.val Q.Y.x))) := by
      rw [w279884 P' a a' A hB]
      simpa using P'.w305260 hC.w633397 hC.w252861 (hm _) (P'.w133803 hC.w041664 _)
    have w183632 : A (Q.Y.x - algebraMap Q.Φ Q.G (P'.val Q.Y.x)) ≠ 0 := fun h => hn1 (Or.inl h)
    have w472461 : P'.v121985 (A (Q.Y.x - algebraMap Q.Φ Q.G (P'.val Q.Y.x))) = 0 := by
      have h0 := (P'.w428718 w183632).1 w720132
      have h1 : ¬ 1 ≤ P'.v121985 (A (Q.Y.x - algebraMap Q.Φ Q.G (P'.val Q.Y.x))) := fun h => hn1 (Or.inr h)
      omega
    exact ((hD Q.Φ Q.G Q.Y P' _ hz).1 a' A hB.1).2.2 w183632 w472461 f hf

end w439130.w902588.v878938
