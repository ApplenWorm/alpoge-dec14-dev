import P.M45628
import P.M64438
import P.M02621

set_option autoImplicit false
noncomputable section
namespace w399838.w424436
open w581521 Matrix MvPolynomial Finset
open w581521.Lie (w290982 w296332)
open w581521.Top (w559729 w925012)
open w581521.W (w039537 v699051 w748115)
open w581521.w926680 (w871141)
open w581521.LT.M (w032377)
def w961495 (F G : Sc) : Prop := w265480 F ∧ ∀ R, w733626 F R ≤ G R
def w837581 (F G : Sc) : Prop := w265480 F ∧ ∀ R, v023688 (w733626 F) R ≤ G R
variable (F : Sc)
def w121271 : Prop := ∀ R (σ : Type) [Fintype σ] [DecidableEq σ], w524132 R → Fintype.card σ ≤ R → (∀ (𝓔 : Set (MvPolynomial σ ℂ)) x, (∀ P ∈ 𝓔, v071449 R P) →
  {y | ∀ P ∈ 𝓔, eval y P = 0}.Countable → (∀ P ∈ 𝓔, eval x P = 0) → w734571 (F R) x) ∧
  ∀ (M : Matrix σ σ ℂ) (l : ℂ) x, w943200 R M → x ≠ 0 → M *ᵥ x = l • x → w123946 (F R) l
def w705646 : Prop := ∀ R (E : w559729), w524132 R → v785579 R E → FiniteDimensional ℚ E ∧ Module.finrank ℚ E ≤ F R ∧
  (∃ K : w032377 E, K.d ≤ F R ∧ w734571 (F R) K.a ∧ w734571 (F R) K.b) ∧
  (∀ (K : w032377 E) (w : Fin K.d → ℝ), (∀ t, ∀ x ∈ E, (K.s t x).im = 0) → (∀ t, w t ≠ 0) → ∃ x ∈ E, w123946 (F R) x ∧ ∀ t, 0 < w t * (K.s t x).re) ∧
  (w296332 E → (∀ E' : w559729, (∀ x, x ∈ E' ↔ x ∈ E ∧ star x = x) → v785579 (F R) E') ∧
    (∃ α ∈ E, w123946 (F R) α ∧ star α = -α ∧ ∀ σ τ : w509195, σ α = τ α → ∀ x ∈ E, σ x = τ x) ∧
    ∃ θ ∈ E, w123946 (F R) θ ∧ IsIntegral ℤ θ ∧ star θ = θ ∧ (∀ σ ρ : w509195, σ θ = ρ θ → LT.A.v921748 E σ ρ) ∧
      ∃ T : Finset w509195, #T ≤ F R ∧ (∀ ρ : w509195, ∃ σ ∈ T, σ θ = ρ θ) ∧ ∀ σ ∈ T, ∀ ρ ∈ T, σ θ = ρ θ → σ = ρ)
def w841100 : Prop := ∀ (D : w063846) 𝔱 y, D.w668408 𝔱 y → D.w481399 𝔱 = 𝔱 →
  let W := fun (l : w295602 D.n ℚ → ℂ) (x : w295602 D.n ℂ) => ∀ a ∈ 𝔱, ad D.L ℂ (v337716 (w729349 a)) *ᵥ x = l a • x
  (∀ x, W 0 x ↔ x ∈ v015092 𝔱) ∧ ⊤ ≤ Submodule.span ℂ {x | ∃ l, W l x} ∧ ∀ l x, W l x → x ≠ 0 → (∀ a ∈ 𝔱, star (l a) = -l a) ∧
    (x ∉ v015092 𝔱 → ∀ x', W l x' → ∃ c : ℂ, x' = c • x)
def w245322 : Prop := ∀ (D : w063846) R (U : w508236 D.n), w812906 R D.L → w496833 R U → U ≤ D.w481399 U → ∀ x ∈ v015092 U, ad D.L ℂ x ^ 3 = -ad D.L ℂ x → w734571 (F R) x
def w926315 : Prop := ∀ n m (L : w148367 n) (L' : w148367 m) (α : Matrix (Fin m) (Fin n) ℚ) J J' E r (A : w290879 r) U (P : w290982 L J E A U),
  (∀ x, α * ad L ℚ x = ad L' ℚ (α *ᵥ x) * α) → w343542 α * ad L ℝ J = ad L' ℝ J' * w343542 α → (∀ i, w871141 α *ᵥ P.e i ≠ 0) → ∀ U', U.map α.mulVecLin = U' →
  ∃ P' : w290982 L' J' E A U', P'.μ = P.μ ∧ (P.v359527 → P'.v359527) ∧ ∀ i, P'.e i = w871141 α *ᵥ P.e i ∧ P'.f i = w871141 α *ᵥ P.f i
def w287672 : Prop := ∀ (D H : w063846) R (φ : Matrix (Fin D.n) (Fin H.n) ℚ) y, w812906 R D.L → φ.rank = H.n →
  (∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) → w496833 R (LinearMap.range φ.mulVecLin) → w734571 R y → ad D.L ℝ (y - w039537 φ H.y₀) * w343542 φ = 0 →
  ∃ (H' : w063846) (β : _) (β' : _) (φ' : Matrix (Fin D.n) (Fin H'.n) ℤ), H'.v463352 H β ∧ H.v463352 H' β' ∧ β * β' = 1 ∧ β' * β = 1 ∧ w039537 β H'.y₀ = H.y₀ ∧
    w224615 H' (F R) ∧ w943200 (F R) φ' ∧ φ'.map (Int.cast : ℤ → ℚ) = φ * β ∧ ∀ x, w684624 x ∈ LinearMap.range φ.mulVecLin ↔ ∃ z, x = φ' *ᵥ z
def w252558 : Prop := ∀ R m (H : Fin m → w063846), w524132 R → m ≤ R → (∀ j, w224615 (H j) R) → ∃ D ι π, Top.U.w878712 D H ι π ∧ w224615 D (F R) ∧
  ∀ j, w599178 (F R) (ι j) ∧ w599178 (F R) (π j)
def w417869 : Prop := w335149 fun D E _ A P R => D.y₀ ≠ 0 → Lie.Ab A (Set.range P.μ) → ∃ D' α, w925012 D D' α 0 ∧ w599178 (F R) α ∧ w224615 D' (F R) ∧
  ∃ r', 2 ≤ r' ∧ ∃ P' : w290982 D'.L D'.y₀ E (CartanMatrix.A r') ⊤, P'.v359527 ∧ (∃ σ, P'.μ σ ≠ 0) ∧ w467740 (F R) P'
def w435048 : Prop := w909851 F ∧ ∀ D c 𝔱 R, w545581 R D c 𝔱 → {U | w933418.w014786 c 𝔱 U}.encard ≤ F R
open w581521.w441269 hiding w943200 w230289 in
def w573397 : Prop := w944105 fun {r} A 𝓜 ϖ s E h ν 𝔪 => ∀ R I I' β π, w524132 R → r ≤ R → #s ≤ R → w734571 R h → w873598 A 𝓜 I I' β → ∃ K K', w943200 (F R) K ∧
  w943200 (F R) K' ∧ (∀ I₁, I ⊆ I₁ → w022185 E h ν (𝔪 I₁) K K') ∧ (∀ C, w145145 (𝔪 I) C → C * K = K * C) ∧ w934137 ν (𝔪 I) (fun i => w938593 s (I' i) (π i)) K K' ∧
  ∀ col, w229600 A 𝓜 ϖ s col I' β π → w441269.w230289 (fun i => w938593 s (I' i) (π i)) K'
def w249512 (R : ℕ) (D : w063846) : Prop := ∃ g ≤ R, ∃ m ≤ R, ∃ c : w174642.v748001 D.L D.y₀ g m, (∀ i, w599178 R (c.ρ i)) ∧ (∀ i, w599178 R (c.z i)) ∧ w734571 R c.t
def w013910 : Prop := w262491 F ∧ ∀ (D : w063846) R, w224615 D R → v699051 D → (∃ g m, Nonempty (w174642.v748001 D.L D.y₀ g m)) → w249512 (F R) D
end w399838.w424436
