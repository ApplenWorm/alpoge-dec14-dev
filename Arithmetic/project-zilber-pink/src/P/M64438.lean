import P.M97843

set_option autoImplicit false
noncomputable section
namespace w399838.w424436
open w581521 Matrix Finset
open w581521.w441269 hiding w943200 w230289 w456900 w559729
open w581521.Top (w559729)
open w581521.W (w039537)
open w581521.w926680 (w871141 w697109)
section
variable (R : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] (E : w559729) (h : ι → ℂ) (ν : w509195 → ι → ℤ) (𝔪 w123794 w389179 : Submodule ℂ (w892880 ι))
def w892023 : Prop := ∃ (k : ℕ) (B : w290879 k) (e : Fin k → w892880 ι) (c : Fin k → ℂ) (μ : w509195 → Fin k → ℤ), (∀ i, w943200 R (e i)) ∧ 2 ≤ k ∧ Bᵀ = B ∧
  B.PosDef ∧ (∀ S : Set (Fin k), S.Nonempty → (∀ i ∈ S, ∀ j, B i j ≠ 0 → j ∈ S) → S = Set.univ) ∧ (∃ σ, μ σ ≠ 0) ∧
  (∀ i, B i i = 2 ∧ e i ≠ 0 ∧ w853093 E (e i) ∧ (e i)ᴴ * diagonal h + c i • (diagonal h * (e i)ᵀ) = 0 ∧
    (∀ σ, e i * v201174 (ν σ) - v201174 (ν σ) * e i = μ σ i • e i) ∧ ∀ j, (i ≠ j → B i j ≤ 0 ∧ e i * (e j)ᵀ = (e j)ᵀ * e i) ∧
      (e j * (e j)ᵀ - (e j)ᵀ * e j) * e i - e i * (e j * (e j)ᵀ - (e j)ᵀ * e j) = B i j • e i) ∧
  IsLeast {W : Submodule ℂ (w892880 ι) | (∀ X ∈ W, v568754 X W) ∧ ∀ i, e i ∈ W ∧ (e i)ᵀ ∈ W} w123794
def w867945 (U U' : Finset ι) : Prop := w265173 h ν w123794 w389179 U U' ∧ ∃ Ψ : Matrix ι ι (MvPolynomial (ι × ι) ℤ), (∀ p q, w117227 R (Ψ p q)) ∧
  let G := fun g : w892880 ι => Ψ.map (MvPolynomial.aeval fun i => g i.1 i.2)
  G 1 = 1 ∧ ∀ g : w892880 ι, g * (1 - v424999 U') = 1 - v424999 U' → (∀ C, w145145 w389179 C → v424999 U' * C * v424999 U' * g = g * (v424999 U' * C * v424999 U')) →
    g.det = 1 → (∀ ζ ∈ Submonoid.closure (spectrum ℂ g), IsOfFinOrder ζ → ζ = 1) → G g * v424999 U' = g * v424999 U' ∧
      (∀ C, w145145 w389179 C → C * G g = G g * C) ∧ (∀ W : Submodule ℂ (w892880 ι), (∀ X ∈ w389179, v568754 X W) → ∃ G', G' * G g = 1 ∧
        ∀ X ∈ W, G g * X * G' ∈ W) ∧ ∀ g', g'ᵀ * diagonal h * g = diagonal h → (G g')ᵀ * diagonal h * G g = diagonal h
def w452652 (D : w063846) (J : w295602 D.n ℝ) (ρ : w295602 D.n ℂ →ₗ[ℂ] w892880 ι) : Prop :=
  w224615 D R ∧ w734571 R J ∧ v785579 R E ∧ Fintype.card ι ≤ R ∧ ∀ k, w943200 R (ρ (Pi.single k 1))
end
variable (F : Sc)
def w788443 : Prop := w944105 fun {r} A 𝓜 _ s E h ν 𝔪 => ∀ R, w524132 R → r ≤ R → #s ≤ F R ∧ (∀ p ∈ s, ∀ i, |p i| ≤ F R) ∧
  ∀ I I' β, w873598 A 𝓜 I I' β → ∀ i, w892023 R E h ν (𝔪 (I' i))
def w825550 : Prop := w944105 fun A 𝓜 ϖ s E h ν 𝔪 => ∀ R I I' β π, w524132 R → #s ≤ R → w734571 R h → w873598 A 𝓜 I I' β → ∃ K K', w943200 (F R) K ∧ w943200 (F R) K' ∧
  (∀ I₁, I ⊆ I₁ → w022185 E h ν (𝔪 I₁) K K') ∧ (∀ C, w145145 (𝔪 I) C → C * K = K * C) ∧ w934137 ν (𝔪 I) (fun i => w938593 s (I' i) (π i)) K K' ∧
  ∀ col, w229600 A 𝓜 ϖ s col I' β π → w441269.w230289 (fun i => w938593 s (I' i) (π i)) K'
def w600981 : Prop := w944105 fun A 𝓜 ϖ s _ h ν 𝔪 => ∀ R I' π n (g : Fin n → _), w524132 R → #s ≤ R → n ≤ R → w151962 A 𝓜 ϖ s I' π g → v542655 A (univ.image g) →
  ∃ U', w867945 (F R) h ν (𝔪 I') (𝔪 (univ.image g)) (w938593 s I' π) U'
def w167015 : Prop := ∀ (D : w063846) R J E r A (P : Lie.w290982 D.L J E (r := r) A ⊤) ϖ (s : Finset (w719592 r)) col (n : w509195 → ℤ), w224615 D R → w467740 R P → #s ≤ R →
  (∀ p ∈ s, ∀ i, |p i| ≤ (R : ℕ)) → (∀ σ, |n σ| ≤ R) → J ∈ D.X → Lie.w296332 E → P.v359527 → w977970 A ϖ s col →
  (∀ σ τ : w509195, ((∀ x ∈ E, τ x = σ x) → n τ = n σ) ∧ ((∀ x ∈ E, τ x = star (σ x)) → n τ = -n σ - 1)) →
  ∃ η : Fin r → ℝ, (∀ i, (η i : ℂ) ∈ E ∧ 0 < η i * (-1) ^ P.μ (.refl ℂ) i) ∧ ∃ ρ, ∃ m ≤ F R, ∃ β ϱ ψ a z,
    w558391 (m := m) J E (fun p : s => ∏ i, (η i : ℂ) ^ p.1 i) (fun σ p => p.1 ⬝ᵥ P.μ σ) (v817012 A ϖ s col univ) ρ β ϱ ψ a z n ∧ w452652 (F R) E D J ρ ∧
      (w734571 (F R) fun p : s => ∏ i, (η i : ℂ) ^ p.1 i) ∧ w943200 (F R) β ∧ w599178 (F R) ψ ∧ w599178 (F R) a ∧ w943200 (F R) z
def w275361 : Prop := (w317678 fun D J E _ _ _ _ _ _ ρ => ∀ R U t, w452652 R E D J ρ → w691908 ρ (w514042 U) t → w599178 (F R) t) ∧
  w309057 fun _ _ _ ι _ _ _ _ _ _ m β _ _ _ _ _ => ∀ R X c, w524132 R → Fintype.card ι ≤ R → m ≤ R → w943200 R β → w943200 R X → w987681 β X c → w599178 (F R) c
def w676976 : Prop := w317678 fun D J E _ _ _ h ν 𝔪 ρ => ∀ R w123794 U t, w452652 R E D J ρ → w441269.v080436 E h ν 𝔪 w123794 U → w892023 R E h ν w123794 → w691908 ρ (w514042 U) t → D.v463352 D t →
  w039537 t J = J → w926680.w524132 D → ∃ H φ c J', w538744 (F R) D t H φ c ∧ w039537 φ J' + c = J ∧ w926680.w524132 H ∧ w472791 (F R) H ∧
    w254209 H J' E h ν w123794 (ρ ∘ₗ (w871141 φ).mulVecLin) ∧ w452652 (F R) E H J' (ρ ∘ₗ (w871141 φ).mulVecLin)
def w460411 : Prop := w309057 fun D J E ι _ _ h ν _ ρ m β ϱ ψ a _ _ => ∀ R (H H' : w063846) (φ : Matrix (Fin D.n) (Fin H.n) ℚ)
  (φ' : Matrix (Fin D.n) (Fin H'.n) ℚ) J' w196975 w123794 w389179 U U' e, w524132 R → Fintype.card ι ≤ R → m ≤ R → w943200 R β →
  w254209 H J' E h ν w123794 (ρ ∘ₗ (w871141 φ).mulVecLin) → w254209 H' w196975 E h ν w389179 (ρ ∘ₗ (w871141 φ').mulVecLin) → w867945 R h ν w123794 w389179 U U' → w987681 β (v424999 U) e →
  ∃ e', e' * e = e' ∧ (∀ b ∈ w697109 ϱ a φ, b * w871141 e' = w871141 e' * b) ∧ w938946 (F R) ϱ ψ a J φ' e'
def w672438 : Prop := ∀ F, w265480 F → w785210 F → w042696 F → w788443 F → w825550 F → w600981 F → w167015 F → w275361 F → w676976 F → w460411 F → w356848 (w733626 F)
end w399838.w424436
