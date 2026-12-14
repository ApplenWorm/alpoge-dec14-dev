import P.M34315
import P.M54779
import P.M90223

set_option autoImplicit false
noncomputable section
namespace w399838.W.w374256
open Matrix w581521 w581521.L w581521.w569026.w449706 Submodule w399838.w930260
open w581521.W (w137743 v699051 w748115 w921278)
abbrev w153377 (D H : w063846) (t : w427199 D.n ℚ) (φ : Matrix (Fin D.n) (Fin H.n) ℚ) : w632472 := (w943200 D).v873474 ((w943200 t).v873474 ((w943200 H).v873474 (w943200 φ)))
variable [Sc] {D H : w063846} {t : w427199 D.n ℚ} {φ ψ} {z : w295602 D.n ℝ} {q : ℚ}
theorem v073241 (Y : w915273 D H t φ ψ z q) (tt : t * t = 1) (s₀ : v699051 D) : (w588642 (w153377 D H t φ) (w943200 q) 1 ∧ w588642 (w153377 D H t φ) (w943200 q⁻¹) 1) ∧
    (w213904 (w153377 D H t φ) 2 w943200 fun M : ℕ => w921278 M φ) ∧ (w213904 (w153377 D H t φ) 7 w943200 fun R : ℕ => z ∈ span ℝ (w569026.w449706.w381933 D t R)) ∧
    ∀ u, u = t ∨ u = φ * ψ → (∀ ω ∈ w137743 D, ω * u = u * ω) → w213904 (w153377 D H t φ) 12 w943200 fun c : ℕ => ∀ D' ι N X, w748115 D D' ι N X →
      ∃ t', t' * ι = ι * u ∧ (∀ ω ∈ w137743 D', ω * t' = t' * ω) ∧ w921278 ((N + 2) ^ c) t' := by
  have k := fun R (s : (w153377 D H t φ).p R) => v129527.v073241 (w428210.1 s.1).1 K.v783589.w085240 K.v783589.w153067 Y tt (w428210.1 s.1).2.1 (w428210.1 s.2.2.1).2.1
    (w448644.1 s.2.1) (w448644.1 s.2.2.2)
  refine ⟨⟨⟨fun R s => ⟨(k R s).1.2.1.trans (w930260.w349825 1 R), (k R s).1.2.2.1.trans (w930260.w349825 1 R)⟩⟩, 
    ⟨fun R s => (w943200 q⁻¹).mono (w448817 (w060607.w128281 (k R s).1.1)) (w930260.w349825 1 R)⟩⟩,
    .v376620 (w004446 φ) fun R s => ⟨_, w930260.w349825 2 R, (k R s).2.2.1.2.1⟩, .v376620 Y.w846178 fun R s => ⟨_, w930260.w349825 7 R, (k R s).2.2.2⟩,
    fun u e c => .v376620 (w569026.w708367.ext s₀ c) fun R s => (v129527.w612393 (w428210.1 s.1).1 s₀ (w428210.1 s.1).2.1 c ?_).imp fun _ h => ⟨h.1.trans (w930260.w349825 12 R), h.2⟩⟩
  rcases e with rfl | rfl
  exacts [(k R s).2.2.1.1, (k R s).2.2.1.2.2]
end w399838.W.w374256
