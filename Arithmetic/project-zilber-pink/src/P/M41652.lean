import P.M40905
import P.M89270
import P.M60102
import P.M34438
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [w399838.w930260.Sc]
set_option autoImplicit false
noncomputable section
namespace w581521.w569026.w708367
open Matrix w581521.L w581521.w240050.w620167 w581521.w926680 w581521.w926680.A
open W (w137743 w093127 w039537 v699051 w748115 w921278 w213904 w739545 w467740)
section
variable {a b c N M : ℕ} {α α' : Matrix (Fin a) (Fin b) ℚ} {β : Matrix (Fin b) (Fin c) ℚ}
end
variable {D₀ D : w063846} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {N X : ℕ}
theorem w132829 (s₀ : v699051 D₀) {s : w427199 D₀.n ℚ} (h : ∀ ω ∈ w137743 D₀, ω * s = s * ω) : w399838.w930260.w213904 ((w399838.w930260.w943200 D₀).v873474 (w399838.w930260.w943200 s)) (w399838.w930260.v836415 3) w399838.w930260.w943200 fun (c : ℕ) => ∀ D ι N X, w748115 D₀ D ι N X →
    ∃ t, t * ι = ι * s ∧ (∀ ω ∈ w137743 D, ω * t = t * ω) ∧ w921278 ((N + 2) ^ c) t := .up (.w095575 (ext s₀ h) fun R b z => w399838.W.v129527.w612393 b s₀ (w399838.w930260.w428210.1 z.1).2.1 h (w399838.w930260.w891315.den b z.2))
theorem w015499 : w411986 := fun _ => ⟨6, fun D X _ _ k B α y T a h => by
  have i := v532646 a k h
  have l : T * (X * B) ^ 2 * B ≤ (X + B + T + 2) ^ 6 := by
    rw [show ∀ S : ℕ, S ^ 6 = S * (S * S) ^ 2 * S from fun S => by ring]
    gcongr <;> omega
  have w858269 : 0 < B := h.elim fun _ k => k.1.trans_le k.2.1
  refine ⟨⟨⟨(isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one _ (v258651 a).e), (v258651 a).h⟩, a.2.2.2⟩, w886663 a, w278755 i ?_,
    fun t => w526998 (w561233 a i t) ((Nat.le_mul_of_pos_right _ w858269).trans l), fun t => w871686 (w626678 a h i t) l,
    fun e j => ⟨fun t => by simpa using w561233 a j t, fun t => by simpa [e] using w626678 a h j t⟩⟩
  exact (Nat.mul_le_mul (by omega) (by omega)).trans ((pow_two (X + B + 2)).ge.trans (Nat.pow_le_pow_right (by omega) (by omega)))⟩
end w581521.w569026.w708367
