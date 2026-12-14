import P.M35247

set_option autoImplicit false
noncomputable section
namespace w399838.w561525
open w581521 w581521.w063846 Matrix MvPolynomial Filter Topology
open w810138 (w478944)
open W (v699051 w748115 v426578 w039537 w093127)
open w926680 (w380327 w816164 Span)
open w240050 (w773707 w151962 w053045 w872068 w705121 w052118 w113903 w608761)
variable (F : ℕ → ℕ)

def w310941 (D : w063846) (b : ℕ) : Prop := ∃ g ≤ b, ∃ m ≤ b, ∃ c : w174642.v748001 D.L D.y₀ g m,
  (∀ i, w599178 b (c.ρ i)) ∧ (∀ i, w599178 b (c.z i)) ∧ ∀ i, w123946 b (c.t i)
def w372395 : Prop := ∀ D R, w224615 D R → v699051 D → w310941 D (F R) ∨
  ∃ D' ι, w224615 D' (F R) ∧ v699051 D' ∧ w599178 (F R) ι ∧ w748115 D D' ι (F R) (F R) ∧ w539048 F D' (F R)
def w367676 : Prop := ∀ D R, w224615 D R → v699051 D → w310941 D R → w170516 F D R

def w597527 : Prop := ∀ D R e, w224615 D R → w705121 D e → ∀ i j, w123946 (F R) (e i j)
def w922431 : Prop := ∀ (D : w063846) α u a, ∀ c ∈ D.X, w625294 D c α → w608761 D u c → u c ≠ 0 → (∀ᶠ x in 𝓝[D.X] c, u (w039537 α x) = a * u x) →
  ∀ᶠ x in 𝓝[D.X] c, u x = u c
def w600981 : Prop := ∀ (D : w063846) (K : w151962 D) M k r (θ : _ → Fin r → ℂ), 0 < M → 3 ∣ M → w053045 M k θ → ∀ x ∈ D.X,
  Function.Injective (fderiv ℂ (fun p i => K.hat k (θ · i) p) (1, K.cd x)) ∧ (∃ O ∈ 𝓝[D.X] x, ∀ a ∈ O, ∀ b ∈ O, w478944 (θ a) (θ b) → a = b) ∧
  ∀ x' ∈ D.X, ∀ θ' : _ → Fin r → ℂ, (∀ i, w608761 D (θ' · i) x') → w478944 (θ x) (θ' x') →
    (∀ j (P : MvPolynomial _ ℂ), P.IsHomogeneous j → (∀ y ∈ D.X, eval (θ y) P = 0) → ∀ᶠ y in 𝓝[D.X] x', eval (θ' y) P = 0) →
    ∃ (ψ : _ → w295602 D.n ℝ) (J : _ → ℂ), ψ x' = x ∧ w608761 D J x' ∧ (∀ i, w608761 D (fun y => K.cd (ψ y) i) x') ∧ ∀ᶠ y in 𝓝[D.X] x', ψ y ∈ D.X ∧ θ' y = J y ^ k • θ (ψ y)
def w885589 : Prop := w309057 F fun D R => ∀ B ≥ R, ∀ M w r (η : _ → Fin r → ℂ) j (κ : Type) [Fintype κ] (f : _ → κ → ℂ), v080436 M B →
  w + r + j + Fintype.card κ ≤ B → w890150 D M w η → Val F D B η → (∀ i, D.w387038 M (w * j) (f · i)) → w806956 D (w * j) f → Val F D B f →
    w309431 D (w123946 (F^[9] B)) j η f
def w550012 : Prop := w309057 F fun D R => ∀ B ≥ R, ∀ M w r (η : _ → Fin r → ℂ), v080436 M B → w + r ≤ B → w890150 D M w η → Val F D B η → ∀ γ ∈ D.w499190 3,
  ∃ A : Matrix (Fin r) (Fin r) ℂ, (∀ i j, w123946 (F^[9] B) (A i j)) ∧ ∀ y ∈ D.X, ∀ i, w964983.v276258 D γ w (η · i) y = (A *ᵥ η y) i
def w732326 (D : w063846) (M w : ℕ) {r : ℕ} (η : w295602 D.n ℝ → Fin r → ℂ) : Prop := w053045 M w η ∧ ‖η D.y₀‖ = 1
def w946095 : Prop := w309057 F fun D R => v753664 F D (w890150 D) R → v753664 (w733626 (w733626 F)) D (w732326 D) R

def w849801 : Prop := ∀ (H D : w063846) (φ : Matrix (Fin D.n) (Fin H.n) ℚ), v699051 H → (∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) →
  ∃ q : ℚ, φᵀ * w825663 D.L ℚ * φ = q • w825663 H.L ℚ
def w050361 : Prop := ∀ (H D : w063846) (φ : Matrix (Fin D.n) (Fin H.n) ℚ) z M R, w224615 H R → w224615 D R → v699051 H → v080436 M R → w599178 R φ → w436018 ℝ R z →
  (∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) → ad D.L ℝ z * w343542 φ = 0 → w343542 φ *ᵥ H.y₀ + z ∈ D.X → ∃ Γ, w816164 H Γ (F R) ∧
    ∀ γ ∈ Γ, ∃ γ' ∈ D.w499190 M, w430843 γ' * φ = φ * w430843 γ ∧ ∀ t, ad D.L ℚ t * φ = 0 → w430843 γ' *ᵥ t = t
def w841169 : Prop := w944105 fun D D' α z M' R => ∃ Γ q k, w816164 D Γ (F R) ∧ 0 < q ∧ q + k ≤ F R ∧ ∀ Ξ : Finset _, ↑Ξ ⊆ D.X → ∃ G, D.w750543 G ∧
  (∀ y ∈ Ξ, G y ≠ 0) ∧ ∀ w f, D'.w387038 M' (q * w) f → w380327 D Γ 1 (k * w) fun y => G y ^ w * f (w343542 α *ᵥ y + z)
def w097590 : Prop := w924324 F → w050361 F → (∀ D R, w224615 D R → v753664 F D (w732326 D) R) → w841169 (w733626 F)
def w731612 : Prop := w309057 F fun D R => ∀ B ≥ R, ∀ M w r (θ : _ → Fin r → ℂ), v080436 M B → w + r ≤ B → w053045 M w θ → Val F D B θ →
  w671894 (F^[9] B) fun p => ∃ y ∈ D.X, w478944 (θ y) p
def w188174 : Prop := w841169 F → w731612 F → w944105 fun D D' α z M' R => ∀ M w w' r r' (θ : _ → Fin r → ℂ) (θ' : _ → Fin r' → ℂ), w161096 F D R → v080436 M R →
  w + r + w' + r' ≤ R → w053045 M w θ → w053045 M' w' θ' → Val F D R θ → Val F D' R θ' → w671894 (w733626 F R) (w547025 D.X θ fun y => θ' (w343542 α *ᵥ y + z))

def w052181 : Prop := w240050.w914087 fun {D} K k {_} θ => ∀ (σ : ℂ ≃+* ℂ) e α N a r (η : _ → Fin r → ℂ), ∀ c ∈ D.X, w625294 D c α → w705121 D e → 0 < N →
  3 ∣ N → w053045 N (k * a) η → σ Complex.I = Complex.I → (∀ i, σ (c i) = c i) → w478944 (σ ∘ η c) (η c) → w780447 σ η →
  w309431 D (fun z => σ z = z) 1 η (w644741 D a θ) → w309431 D (fun z => σ z = z) 1 η (w644741 D a (w113903 D α k θ)) →
    w052118 σ fun d => K.w031389 d k θ θ ∧ ∃ t : ℂ, t ≠ 0 ∧ K.w031389 d (k * a) η (t • η)
def w351692 : Prop := w309057 F fun D R => v753664 F D (w732326 D) R → ∀ K Y, w943200 F Y R → ∀ B ≥ R, ∀ N, v080436 N B → ∀ σ, w409063 (w733626 (w733626 F) B) σ →
  w052118 σ (w161820 (D := D) K Y N)
def w866334 : Prop := ∀ D R, w224615 D R → w161096 F D R ∧ v753664 F D (w732326 D) R
def w931785 : Prop := w265480 F → w372395 F → w367676 F → w986109 F → w221024 F → w924324 F → w883958 F →
  (∀ G, w265480 G → (w221024 G → w224932 G) ∧ (w883958 G → w424432 G) ∧ w956105 G ∧ w116636 G ∧ w946095 G) → w866334 (w733626^[9] F)
def w408297 : Prop := w265480 F → w240050.w838718 → w240050.w599659 → w866334 F → w924324 F → w050361 F →
  (∀ G, w265480 G → w097590 G ∧ w731612 G ∧ w188174 G ∧ w351692 G ∧ w809085 G) → w811516 (w733626^[9] F)

end w399838.w561525
