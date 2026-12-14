import P.M95536
import P.M89270
import P.M34438
import P.M36881
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [w399838.w930260.Sc]
set_option autoImplicit false
noncomputable section
namespace w581521.w569026.w725121
open Matrix w581521.L w581521.w926680 w581521.w964983.P w581521.w569026.w708367 w810138.w250134 MvPolynomial
open W (w137743 w093127 w039537 v699051 w748115 w921278 w213904 w739545 w467740 w409063 w225675 w997872 v426578 Int v658437 v413262 w134706)
open w964983 (v930430 v376252 w731612)
variable {D : w063846} {Γ : Subgroup (w473129 D.n)} {γ : w473129 D.n} {l t : w427199 D.n ℚ} {y : w295602 D.n ℝ} {B k Y : ℕ} {f g : w295602 D.n ℝ → ℂ}
def w056091 : Prop := w246695 (w185926 := (w399838.w930260.v836415 40)) (Sₜ := w399838.w930260.w632472.top) fun c D X _ t => ∀ Γ Y B, w816164 D Γ Y → ∃ s : Finset (w427199 D.n ℚ), s.card ≤ (X + Y + B + 2) ^ c ∧
  ∀ i l, w925012 D B (t i) l → (w409063 D (w093127 l)).Nonempty ∧ (∃ γ ∈ Γ, w277309 γ * l * w277309 γ⁻¹ ∈ s) ∧ ∀ γ ∈ Γ, w925012 D B (t i) (w277309 γ * l * w277309 γ⁻¹)
theorem w056091.w570199 : w056091  → w943397  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w056091.coe : Coe (w056091 ) (w943397 ) := ⟨w056091.w570199⟩
theorem w599772 (gp : v508713) (w857745 : w260610) (w361913 : w537372) (w377640 : w325972) (w261767 : w747308) : w056091 := fun D₀ y₀ t₀ C n => by
  classical
  obtain ⟨c₁, _, -, h1⟩ := w261767 D₀ y₀ t₀ C n
  obtain ⟨⟨c₂, h2⟩, c₃, h3⟩ := w377640 n, w361913 n
  obtain ⟨c, hc⟩ : w399838.w930260.w497977 fun W => (W + (W ^ c₁ + (W + W ^ c₁) ^ c₂)) ^ c₃ := .v376620 <| show w497977 _ from by pb
  refine ⟨c, (), trivial, fun D ι X t s hn b E Γ Y B L => ?_⟩
  obtain ⟨S, s1, s2⟩ := h3 D X hn s b.2.2.2.2.1 Γ Y ((X + B + 2) ^ c₁ + (X + (X + B + 2) ^ c₁ + 2) ^ c₂) L
  have p : (X + B + 2) ^ c₁ ≤ (X + Y + B + 2) ^ c₁ := Nat.pow_le_pow_left (by omega) _
  have p' := Nat.pow_le_pow_left (show X + (X + B + 2) ^ c₁ + 2 ≤ X + Y + B + 2 + (X + Y + B + 2) ^ c₁ by omega) c₂
  refine ⟨S.image (·.1), Finset.card_image_le.trans (s1.trans ((Nat.pow_le_pow_left (by omega) _).trans (hc _ (by omega)))),
    fun i l m => ?_⟩
  obtain ⟨-, w456816, -, k⟩ := h1 D ι X t s hn b E
  obtain ⟨-, -, w456038, -, k⟩ := k i
  obtain ⟨w674330, -, w399631⟩ := k B l m
  have x : ∃ x, x ∈ w409063 D (w093127 l) := m.elim fun α a => ⟨w039537 α (w039537 ι y₀), a.1.1.2.2.2 _ w456816.1, by
    change w039537 _ _ = _
    rw [← w528135 l, a.2, w528135, w456038]⟩
  obtain ⟨y₁, w223984, y2, -⟩ := h2 D X hn s b.2.2.2.2.1 _ l _ w674330 w399631 x.choose_spec
  obtain ⟨γ, g, q, w087246, w105579, -⟩ := s2 l y₁ w674330 (w278755 w399631 (by omega)) w223984.2 (w526998 y2 (by omega))
  exact ⟨x, ⟨γ, g, Finset.mem_image.2 ⟨q, w087246, by rw [← w105579, mul_assoc, (w745033 γ).1, mul_one]⟩⟩,
    fun γ g => w930779 gp w857745 s (L.1 g) m⟩
variable (D Γ)
variable {D Γ}
end w581521.w569026.w725121
