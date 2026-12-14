import P.M83926
import P.M62117
import P.M00159

set_option autoImplicit false
noncomputable section
namespace w399838.w651187
open w581521 Matrix
open w810138 (w300491 v460876 w499241 w814753 w217070 w040329)
open w299695 (E w767388)
open w399838.B (w434890 w594461)
open w581521.w926680 (w775528 w576462)
open Module (finrank)
def w268332 {g : ℕ} (τ : w300491 g) (N : ℕ) : Prop := τ ∈ w499241 g ∧ ∃ U : Set (v460876 g ℤ), (∀ A ∈ U, (∀ A' ∈ U, A * A' = A' * A) ∧
  w040329 τ * A.map Int.cast = A.map Int.cast * w040329 τ ∧ w576462 A ≤ N) ∧ w040329 τ ∈ Submodule.span ℝ ((fun A => A.map Int.cast) '' U)
def w299624 : Prop := ∀ g M, 0 < M → w299695.w499190 g ∣ M → w767388 g M (E 90 M) ∧ w299695.w587303 g M (E 90 M)
def w505216 : Prop := ∀ g M b, w767388 g M b → w299695.w587303 g M b → ∃ c ≤ A 30 b, ∀ (τ : w300491 g) N, w268332 τ N →
  ∃ k, w810138.w645496.w231743 M k τ ∧ finrank ℚ k ≤ (N + 2) ^ c ∧ w810138.w645496.v489348 M k τ ((N + 2) ^ c)
def w821544 : Prop := ∀ R (k : IntermediateField ℚ ℂ) z, w524132 R → FiniteDimensional ℚ k → finrank ℚ k ≤ R → z ∈ k → W.w134706 R z → w123946 (A 3 R) z
def w693564 : Prop := ∀ g M 𝒯, w810138.w816164 g M 𝒯 → ∀ (D : w063846) r τ B q p b 𝒥, W.v699051 D → w775528 (g := g) D 1 r τ B q → w926680.w385834 D 1 τ p b 𝒥 →
  ∀ Γ Y k f, w926680.w816164 D Γ Y → w926680.w380327 D Γ 1 (p * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖w926680.w514042 D τ M b 𝒥 y‖ ^ k
def w338608 : Prop := B.w189009 fun D g _ c R => w434890 g R → ∀ τ, B.w925012 c τ → ∃ N, 0 < N ∧ N ≤ E 20 R ∧ ∀ M, 0 < M → 3 ∣ M → ∀ δ : w810138.w467740 g,
  w217070 (N * M) δ.1 1 → ∀ x ∈ D.X, ∀ x' ∈ D.X, τ x' = w810138.v089970 δ.1 (τ x) → ∃ γ ∈ D.w499190 M, w594461 τ γ δ
def w026662 : Prop := B.w189009 fun D _ _ c R => ∀ τ, B.w925012 c τ → ∀ y, w561525.w145145 D R y → w268332 (τ y) (A 30 R)
def w696546 (F : ℕ → ℕ) : Prop := ∀ D R, w224615 D R → W.v699051 D → (∃ g m, Nonempty (w174642.v748001 D.L D.y₀ g m)) → w561525.w310941 D (F R)
def w781935 : Prop := ∀ F, w265480 F → w424436.w763747 F → w424436.w696546 F → w696546 (w733626 F)
def w440744 : Prop := B.w775030 → B.w294052 → B.w962713 → B.w660895 → B.w510500 → B.w512818 → w299624 → w505216 → w821544 → w693564 → w338608 → w026662 →
  ∀ F, w265480 F → w561525.w367676 (w733626 F)
end w399838.w651187
