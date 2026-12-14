import P.M93709
import P.M89270
import P.M03807
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [w399838.w930260.Sc]
set_option autoImplicit false
noncomputable section
namespace w581521.w569026.w725121.H
open Matrix w581521.L w581521.w926680 w581521.w964983.P w581521.w569026.w708367 w810138.w250134 MvPolynomial
open W (w137743 w093127 w039537 v699051 w748115 w921278 w213904 w739545 w467740 w409063 w225675 w997872 v426578 Int v658437 v413262 w134706)
open w964983 (v930430 v376252 w731612)
variable {D : w063846} {κ κ' : Type} {β β' : ℝ}
theorem w950818 : w581521.w643685.w296111 → w581521.w643685.w060332 → w581521.w643685.w451561 := fun w992991 w606759 D₀ y₀ t₀ C n => by
  obtain ⟨c₁, ⟨w₀, η⟩, ⟨w579066, w512593⟩, h1⟩ := w992991 D₀ y₀ t₀ C n
  obtain ⟨_, _, _, _, _, _, C'⟩ := C
  obtain ⟨c₂, _, -, h2⟩ := w606759 η w512593 D₀ y₀ t₀ C'.cut n
  obtain ⟨a₁, p1⟩ : w399838.w930260.w497977 fun W => W + (W + W ^ n ^ 2) ^ c₂ := .v376620 <| show w497977 _ from by pb
  obtain ⟨a₂, p2⟩ : w399838.w930260.w497977 fun W => (W ^ a₁ + (W + W ^ a₁ + (W ^ a₁) ^ c₂) ^ c₁ + 2) ^ c₂ := .v376620 <| show w497977 _ from by pb
  beta_reduce at p1 p2
  refine ⟨a₁ + a₂, w₀, w579066, fun D ι X t s hn b E M w B m0 w894543 ⟨k, hk⟩ => ?_⟩
  have w456038 : k ≤ w := hk ▸ Nat.le_mul_of_pos_left k w579066
  have q : ∀ W, X + M + w + 2 ≤ W → W + (X + M ^ D.n ^ 2 + w + 2) ^ c₂ ≤ W ^ a₁ := fun W l => le_trans (by
    have : M ^ D.n ^ 2 ≤ W ^ n ^ 2 := by gcongr <;> omega
    exact Nat.add_le_add_left (Nat.pow_le_pow_left (by omega) _) _) (p1 W (by omega))
  obtain ⟨W, hW⟩ : ∃ W, W = X + M + w + B + 2 := ⟨_, rfl⟩
  have w087246 := q W (by omega)
  obtain ⟨F, hF⟩ := h1 D ι X t s hn b E M k (W ^ a₁) ((W ^ a₁) ^ c₂) m0 w894543
  obtain ⟨r, z, w', v, w617143, w020316, w209388, w574720, w251368⟩ := h2 D ι X t s hn b E _ _ _ w _ F (w441847 m0 w894543) (by omega) (by positivity) (hk ▸ hF)
  refine ⟨r, z, w', v, w617143, ⟨fun i => w484330.1 (w020316.1 i), fun f h => w020316.2 f (w484330.2 h)⟩, w209388.trans ((Nat.le_add_left _ _).trans
    ((q _ le_rfl).trans (Nat.pow_le_pow_right (by omega) (by omega)))), w574720, fun l y u e x v0 z0 =>
      w307819 (w251368 l y (w921753 u (by omega)) e (w871686 x (by omega)) v0) ?_ z0 fun i => ⟨some i, rfl⟩⟩
  have : (W ^ a₁ + (X + M + k + W ^ a₁ + (W ^ a₁) ^ c₂ + 2) ^ c₁ + 2) ^ c₂ ≤ (X + M + w + B + 2) ^ (a₁ + a₂) :=
    hW ▸ le_trans (by gcongr (_ + ?_ ^ _ + _) ^ _; omega) ((p2 W (by omega)).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  exact mod_cast this
end w581521.w569026.w725121.H
