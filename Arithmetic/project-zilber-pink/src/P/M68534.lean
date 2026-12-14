import P.M25263
import P.M19091
import P.M64508

set_option autoImplicit false
noncomputable section
namespace w581521.w248003
open Matrix NumberField Module
open L (w954675)
open w692049 (w793557 w277309 w962158 v080436 v155653)
open E (w870640 w767836 v734540 w202300 w722121)
open w209888 hiding v921748 v893965 w565168
open w608183 (Val w779333 v921748 w943200 v071449 w288919)
open w926680 (w871141 v782114)
open w581521.Top (w976102 w488272)
def w236305 (mm : ℕ) {D : w063846} (C : D.v410370) (y : w295602 D.n ℝ) (U : w508236 D.n) (t : w295602 D.n ℤ) {p : ℕ} (v : w793557 p) (E : ℕ) (x : w295602 D.n ℝ) (w : ℕ → w473129 D.n)
    (𝔱 : w508236 D.n) (δ₀ : w427199 D.n ℚ) : Prop := 3 < p ∧ ∃ r₀ γ c e δ, C.w180751 v.σ y y γ ∧ w306800.w528174 C v r₀ y γ c E e x w 𝔱 δ₀ δ ∧
  w399838.w814828.w590871 mm p E (v657442 D U ⊔ w525304 D U t) t y x γ w 𝔱
def w746515 (mm : ℕ) : Prop := ∀ D : w063846, ∃ c : ℕ, ∀ 𝔱 x B a f d, D.w668408 𝔱 x → w255866 D 𝔱 B a f d → 0 < mm → ∃ d', 0 < d' ∧ d' ≤ (B + 2) ^ c ∧
  ∀ (l : ℕ) [Fact l.Prime] (N : ℕ), ¬ l ∣ d' → 0 < N → N.Coprime l → ∃ (s : w427199 D.n ℚ) (q : ℕ) (A : w427199 D.n ℤ), D.Hom D s ∧
    (∀ b ∈ 𝔱, s *ᵥ b = b) ∧ q.Coprime (l * N) ∧ w962158 q s ∧ (q : ℚ) • (s - 1) = (N : ℚ) • w277309 A ∧
      s ∈ Algebra.adjoin ℚ {ad D.L ℚ (w684624 a)} ∧ w287700 0 ⊤ (w076561 l 𝔱) (v734540 (s ^ mm))
variable (S : w911996)
namespace w172155.N
def w346609 {D : w063846} (C : D.v410370) (y : w295602 D.n ℝ) (U : w508236 D.n) (t : w295602 D.n ℤ) {p : ℕ} (v : w793557 p) (E : ℕ) (x : w295602 D.n ℝ) (w : ℕ → w473129 D.n)
    (𝔱 : w508236 D.n) (δ₀ : w427199 D.n ℚ) : Prop := 3 < p ∧ ∃ r₀ γ c e δ, C.w180751 v.σ y y γ ∧ w306800.w528174 C v r₀ y γ c E e x w 𝔱 δ₀ δ ∧
  w399838.w764516.w634059 p (v657442 D U ⊔ w525304 D U t) t y x w 𝔱
def w263970 {D : w063846} {C : D.v410370} {k y} (R : w878481 C k y) (U : w508236 D.n) (t : w295602 D.n ℤ) (e : w427199 D.n ℂ) (K : w870640) (N : ℕ) (s : w239167 k) : Prop :=
  0 < N ∧ ∀ p (v : w793557 p) (σ : w239167 k) E x w 𝔱 δ₀, v.σ = σ → ¬ p ∣ N → R.w915899 N σ s → w346609 C y U t v E x w 𝔱 δ₀ → w890150 D.L e (w368920 e 𝔱) K
def w920300 : Prop := w046856 S fun _ D _ k _ R U t _ => ∀ e (K : w870640) (G₀ : Subgroup (w239167 k)), w107230 D U e → FiniteDimensional ℚ K → G₀.index ≠ 0 →
  ∃ N, ∃ s ∈ G₀, w263970 R U t e K N s
def w951947 : Prop := w722121 → w275183 S → w101737 → w920300 S
end w172155.N
def w031466 (mm : ℕ) : Prop := ∀ D U₀, w488272 D U₀ → v782114 D → ∃ c N₀ : ℕ, 0 < N₀ ∧ ∀ y ∈ w398963 U₀, ∀ k η U t (B : ℕ), (S.C D).w231743 k y → (S.C D).v489348 k y η →
  w997872 D y U t B → let X : ℝ := finrank ℚ k + η + B + 2
  ∃ (r : ℕ) (k₁ : w870640), 0 < r ∧ Real.log r ≤ X ^ c ∧ FiniteDimensional ℚ k₁ ∧ finrank ℚ ↥(k ⊔ k₁) ≤ c * finrank ℚ k ∧ w581013 r (w239167 k₁) ∧
    ∀ k' (R : w878481 (S.C D) k' y) p (v : w793557 p) (σ : w239167 k') d, k₁ ≤ k' → w293723.w686899 v → v.σ = σ → ¬ p ∣ r → R.w915899 N₀ σ 1 → R.w759782 σ p d →
      ∃ E x w 𝔱 δ₀, w236305 mm (S.C D) y U t v E x w 𝔱 δ₀ ∧ (E : ℝ) ≤ (X + p) ^ c
def w797650 (mm : ℕ) : Prop := w046856 S fun c D C k y R U t B => ∀ p (v : w793557 p) (σ : w239167 k) E x w 𝔱 δ₀, v.σ = σ → w236305 mm C y U t v E x w 𝔱 δ₀ →
  ∃ (d : ℕ) (𝓑 : Finset ℕ), 0 < d ∧ d ≤ (B + E + 2) ^ c ∧ 2 ^ 𝓑.card ≤ E ∧ ∀ (l : ℕ) [Fact l.Prime] W, ¬ l ∣ d * p → l ∉ 𝓑 →
    w119390 p w W → w287700 c (w076561 l (v657442 D U)) ((w076561 l 𝔱).map W.mulVecLin) (R.ϱ l σ)
def w923777 (mm : ℕ) : Prop := ∀ f : ℕ, w046856 S fun c D C k y R U t B => ∀ e (K : w870640) [NumberField K] p (v : w793557 p) (σ : w239167 k) (E : ℕ) x w 𝔱 δ₀, w107230 D U e →
  finrank ℚ K ≤ f → v.σ = σ → w236305 mm C y U t v E x w 𝔱 δ₀ → w890150 D.L e (w368920 e 𝔱) K →
  ∃ N, w172155.N.w263970 R U t e K N σ ∧ (N : ℝ) ≤ (B + Real.log (p + E) + Real.log |(discr K : ℝ)| + 2) ^ c
def w588746 (mm : ℕ) : Prop := ∀ D' : w063846, w046856 S fun c D C k y R U t _ => ∀ y' (R' : w878481 (S.C D') k y') U' β e e' ψ (K : w870640) p (v : w793557 p) (σ : w239167 k)
  (E d m : ℕ) x w 𝔱 δ₀, w767836 D' U' y' → v033979 ψ U U' β e e' → v.σ = σ → w236305 mm C y U t v E x w 𝔱 δ₀ → w890150 D.L e (w368920 e 𝔱) K → R'.w759782 σ p d →
  0 < m → (∀ (l : ℕ) [Fact l.Prime] (j : ℕ), ∀ a ∈ U, R'.ϱ l σ ^ (m * j) *ᵥ w827376 (β *ᵥ a) = w693447 β *ᵥ R.ϱ l σ ^ (m * j) *ᵥ w827376 a) →
  ∀ M, v080436 p M → ∃ x' w123008 δ, minpoly ℚ δ = minpoly ℚ δ₀ ∧ v261831 D y U t ((E + d) ^ c) x' w123008 δ ∧ w420888 ψ p ((E + d) ^ c) δ ∧ w346320 D K e w123008 ∧
    v155653 C v ((E + d) ^ c) M x' y ∧ v155653 C v ((E + d) ^ c) M y x'
theorem w236305.w570199 {mm D C y U t p v E x w 𝔱 δ₀} (h : @w236305 mm D C y U t p v E x w 𝔱 δ₀) : w172155.N.w346609 C y U t v E x w 𝔱 δ₀ :=
  let ⟨w042049, r₀, γ, c, e, δ, a, k, s⟩ := h; ⟨w042049, r₀, γ, c, e, δ, a, k, s.2⟩
end w581521.w248003
namespace w399838.w693945
open w581521 w248003
open w581521.Top (w488272)
open w926680 (v782114)
variable (S : w911996) (D D' : w063846) (U₀ : w508236 D.n) (m f R : ℕ)
def w001724 := w265926 fun h : w031466 S m ∧ w488272 D U₀ ∧ v782114 D => h.1 D U₀ h.2.1 h.2.2
def w700725 := w236842 fun h : w746515 m => h D
def w015689 := w236842 fun h : w797650 S m => h D
def w000926 := w236842 fun h : w923777 S m => h f D
def w645843 := w236842 fun h : w588746 S m => h D' D
structure w616840 : Prop where
  w996693 : w488272 D U₀
  sz : w117227 D R
  w457948 : (S.C D).r 3 ≤ R ∧ w123946 R ((S.C D).ζ 3)
  w444202 : ∃ c ≤ R, ∃ n ≤ R, w020244 S D c n
  w265582 : ∃ r₀ ≤ R, ∃ _ : Fact r₀.Prime, 2 < r₀ ∧ (∀ y ∈ D.X, y ∈ w398963 U₀ → w306800.w943200 D r₀ y) ∧ w814828.v426013 S D R r₀
def w412101 : Prop := ∀ D U₀ R, v523025 R → w616840 S D U₀ R → ∃ c ≤ A 300 R, w778508 S D U₀ c
def w348263 : Prop := ∀ D D' U₀ w804857 f R, v523025 R → w616840 S D U₀ R → w252188 D R → w616840 S D' w804857 R → f ≤ R → ∃ c ≤ A 300 R, w099383 S D D' U₀ w804857 f c
def w385604 : Prop := F.w249175 → F.w311857 → F.w814132 → F.w997614 → w581521.w883958 → w581521.w112019 → w234091.w481345 → w293723.w435401 → w810138.w527224.w248785 → w764516.w161089 →
  ∀ S, w209888.Ext S → w209888.w275183 S → w209888.w101737 → w412101 S ∧ w348263 S
end w399838.w693945
