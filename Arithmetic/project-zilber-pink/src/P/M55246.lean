import P.M13999
import P.M89270
import P.M36881
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [w399838.w930260.Sc]
local instance (priority := 500) w399838.w930260.w331083 {Sₜ w324884} {w110917 : Type} {w973708 : w110917 → ℝ} {n : w110917 → ℕ} [w689790 : w399838.w930260.w488775 Sₜ (w399838.w930260.w369169 w973708 fun w187536 => delta% w581521.w926680.U.e2 (n w187536)) w324884] : w399838.w930260.w488775 Sₜ (w399838.w930260.w369169 w973708 fun w187536 => w581521.w926680.U.e2 (n w187536)) w324884 := w689790
local instance (priority := 500) w399838.w930260.w719473 {Sₜ w324884} {w110917 : Type} {w973708 : w110917 → ℝ} {n : w110917 → ℕ} [w689790 : w399838.w930260.w488775 Sₜ (w399838.w930260.w369169 w973708 fun w187536 => delta% w581521.w926680.U.w221971 (n w187536)) w324884] : w399838.w930260.w488775 Sₜ (w399838.w930260.w369169 w973708 fun w187536 => w581521.w926680.U.w221971 (n w187536)) w324884 := w689790
local instance w399838.w930260.w993803 {Sₜ w324884} {n : ℕ} [w689790 : w399838.w930260.w488775 Sₜ (w399838.w930260.w943200 (delta% w581521.w926680.U.e2 n)) w324884] : w399838.w930260.w488775 Sₜ (w399838.w930260.w943200 (w581521.w926680.U.e2 n)) w324884 := w689790
local instance w399838.w930260.w102898 {Sₜ w324884} {n : ℕ} [w689790 : w399838.w930260.w488775 Sₜ (w399838.w930260.w943200 (delta% w581521.w926680.U.w221971 n)) w324884] : w399838.w930260.w488775 Sₜ (w399838.w930260.w943200 (w581521.w926680.U.w221971 n)) w324884 := w689790
set_option autoImplicit false
noncomputable section
namespace w581521.w926680.U
open Matrix w581521.L
open W (w093127 w039537 w921278 w739545 w409063 w056596 w467740 v699051)
open N.A (w553413 w111766 w559729 Dual w103826 w117227 w779923 w448819 w030276 w112414 w973318 w857025)
open N.w931005 (w374330 v401834 w790841 w271337 w128473 w094945)
open scoped N.w931005
variable {n : ℕ} {D : w063846}
theorem w567038 (w : w349292) : w278842 (w185926 := (w399838.w930260.v836415 9)) (Sₜ := w399838.w930260.w632472.top) fun c D X => 0 < c ∧ ∀ Z y, w739545 D Z y → ∃ P, w676976 D y P ((X + Z + 2) ^ c) := fun n =>
  let (.intro (b := _) c w) := w n
  ⟨c + 1, fun D X l s d => ⟨c.succ_pos, fun Z y k =>
    have Y : (2 : ℝ) ≤ X + Z + 2 := le_add_of_nonneg_left (by positivity)
    (w D X l s d 3 Z y k).1.imp fun P a => ⟨k.1, Y.trans (le_self_pow₀ (by linarith) c.succ_ne_zero), fun i => by
      rw [w011331, ← w564210]
      exact (a i).trans (w487574 Y c.le_succ)⟩⟩⟩
theorem w552254 (w : w349292) : w537372 := fun n => by
  classical
  obtain ⟨c, w⟩ := w567038 w n
  refine ⟨1 + c * (e2 n + (w221971 n + 3 * n + 4 + 3) * (3 * (n * n))), fun D X l s d Γ Y B v => ?_⟩
  obtain ⟨c0, w⟩ := w D X l s d
  have x0 : (0 : ℝ) ≤ X := X.cast_nonneg
  have w277002 : (0 : ℝ) ≤ B := B.cast_nonneg
  have t1 : (X + B + 2 : ℝ) ≤ (X + B + 2) ^ c := le_self_pow₀ (by linarith) c0.ne'
  obtain ⟨S, c1, c2⟩ := w527623 l (T := (X + B + 2) ^ c) (by linarith)
  obtain ⟨R, r1, r2⟩ := v282031 v
  refine ⟨(R ×ˢ S).image fun p => (w277309 p.1 * p.2.1 * w277309 p.1⁻¹, v089970 p.1 p.2.2), Finset.card_image_le.trans ?_, fun α x a b e k => ?_⟩
  · rw [← pow_mul] at c1
    rw [Finset.card_product, pow_add, pow_one]
    exact Nat.mul_le_mul (by omega) (le_trans (by exact_mod_cast c1) (Nat.pow_le_pow_left (show X + B + 2 ≤ _ by omega) _))
  obtain ⟨P, u⟩ := w B x k
  obtain ⟨γ, g, p, m, e1, e2, w694113, w033666⟩ := c2 B α x P (by linarith) a b e u
  obtain ⟨δ, m', g', g2⟩ := r2 γ g
  have r := w314604 g'
  refine ⟨_, g2, _, Finset.mem_image_of_mem _ (Finset.mk_mem_product m' m), ?_, ?_, r.2 _ w694113, ?_⟩
  · show w656176 ℚ δ * p.1 * w656176 ℚ δ⁻¹ * w656176 ℚ (δ * γ) = w656176 ℚ (δ * γ) * α
    rw [mul_assoc, ← w283727, inv_mul_cancel_left, w283727, mul_assoc, mul_assoc]
    exact congrArg _ e1
  · show w093127 _ *ᵥ w656176 ℝ δ *ᵥ p.2 = w656176 ℝ δ *ᵥ p.2
    rw [w083786, w083786, w280287, w280287, mulVec_mulVec, mul_assoc, (w619373 δ).2, mul_one, ← mulVec_mulVec]
    exact congrArg _ e2
  · rw [← w128473, ← w187285 r.1, mulVec_sub] at w033666
    rw [← w128473, v286093.w963817]
    exact w033666
theorem w414479 : w335450 := fun _ => w552254
end w581521.w926680.U
