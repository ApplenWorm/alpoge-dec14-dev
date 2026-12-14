import P.M71329
import P.M32383
import P.M97263
import P.M34871
import P.M41079

set_option autoImplicit false
noncomputable section
namespace w399838.w424436
open w581521 Matrix MvPolynomial
open w581521.Lie (w290982 w296332 v200799 w041377 w301072 w464435)
open w581521.Top (w559729 v930451 w925012 w565168)
open w581521.W (w039537 w093127 v699051 w748115)
open w581521.w926680 (w871141 w373212 w697109 w651324 w704127)
abbrev Sc := ℕ → ℕ
abbrev w509195 := ℂ ≃+* ℂ
abbrev w290879 (r : ℕ) := Matrix (Fin r) (Fin r) ℤ
def w965988 (X : Sc → Prop) : Prop := ∀ F, w265480 F → X (w733626 F)

section
variable (R : ℕ) {n : ℕ}
def w734571 {σ K : Type} [CommRing K] (x : σ → K) : Prop := ∀ i, w123946 R (x i)
def w943200 {σ τ K : Type} [CommRing K] (M : Matrix σ τ K) : Prop := ∀ i j, w123946 R (M i j)
def w812906 (L : w148367 n) : Prop := w524132 R ∧ v721114 L R
def w496833 (U : w508236 n) : Prop := U ≤ Submodule.span ℚ {x ∈ U | w734571 R x}
def v785579 (E : w559729) : Prop := E ≤ IntermediateField.adjoin ℚ {z ∈ E | w123946 R z}
def w467740 {L : w148367 n} {J E r U} {A : w290879 r} (P : w290982 L J E A U) : Prop := v785579 R E ∧ ∀ i, w734571 R (P.e i) ∧ w734571 R (P.f i)
def w413510 {L : w148367 n} {J E} {ι : Type} [Fintype ι] [DecidableEq ι] (Q : LT.M.v208099 L J E ι) : Prop :=
  Fintype.card ι ≤ R ∧ w734571 R Q.h ∧ ∀ k, w943200 R (Q.ρ (Pi.single k 1))
variable (D : w063846)
def w179994 (E : w559729) (P : v930451 D E → Prop) : Prop := w224615 D R ∧ v785579 R E ∧ ∃ p : v930451 D E, P p ∧ ∀ j, w467740 R (p.P j)
def w488272 (U₀ : w508236 D.n) : Prop := w496833 R U₀ ∧ Top.w042895 D U₀ ∧ ∃ E, w179994 R D E v930451.v783589 ∧
  ∃ r ≤ R, r.Prime ∧ 3 < r ∧ w565168 r (Module.finrank ℚ U₀) E
def w472791 : Prop := w224615 D R ∧ ∃ J ∈ D.X, ∃ (E : _) (r : ℕ) (A : w290879 r) (P : w290982 D.L J E A ⊤), w296332 E ∧ P.v359527 ∧ Aᵀ = A ∧ 2 ≤ r ∧ w467740 R P
def w545581 (c : w295602 D.n ℝ) (𝔱 : w508236 D.n) : Prop := w224615 D R ∧ w933418.w524132 D c 𝔱 ∧ w496833 R 𝔱 ∧ w734571 R c
def w989857 (y : w295602 D.n ℝ) (t : Fin 2 → w427199 D.n ℚ) : Prop := w926680.v468098 D y t ∧ w472791 R D ∧ w734571 R y ∧ ∀ i, w599178 R (t i)
def w538744 (t : w427199 D.n ℚ) (H : w063846) (φ : Matrix (Fin D.n) (Fin H.n) ℚ) (c : w295602 D.n ℝ) : Prop := w651324 D t H φ c ∧ w224615 H R ∧ w599178 R φ ∧ w734571 R c
variable {D} {m k : ℕ} (ρ : Fin D.n → w427199 m ℚ) (ψ a : w427199 m ℚ)
def w938946 (y : w295602 D.n ℝ) (φ : Matrix (Fin D.n) (Fin k) ℚ) (e : w427199 m ℚ) : Prop := w926680.w055914 ρ ψ a y φ e ∧ w599178 R e ∧
  ∃ Ψ : w427199 m (MvPolynomial (Fin m × Fin m) ℚ), (∀ i j, v071449 R (Ψ i j)) ∧ ∀ g G : w427199 m ℂ, G = Ψ.map (aeval fun i => g i.1 i.2) →
    gᵀ * w871141 ψ * g = w871141 ψ → g * (1 - w871141 e) = 1 - w871141 e → (∀ c ∈ w697109 ρ a φ, w871141 e * c * w871141 e * g = g * (w871141 e * c * w871141 e)) →
    (∀ p ∈ Algebra.adjoin ℂ {w871141 a}, p * p = p → (1 - p + p * g).det = 1) →
    (∀ ζ ∈ Submonoid.closure (spectrum ℂ g), IsOfFinOrder ζ → ζ = 1) → (g = 1 → G = 1) ∧ G * w871141 e = g * w871141 e ∧
      Gᵀ * w871141 ψ * G = w871141 ψ ∧ (∀ c ∈ w697109 ρ a φ, c * G = G * c) ∧ (∀ x, ∃ x', G * w373212 ρ x = w373212 ρ x' * G) ∧
      ∀ x, ∃ x', G * w373212 ρ (w871141 φ *ᵥ x) = w373212 ρ (w871141 φ *ᵥ x') * G
structure w413502 (y : w295602 D.n ℝ) (z : w427199 m ℝ) (t : Fin 2 → w427199 D.n ℚ) (e : Fin 2 → w427199 m ℚ) : Prop where
  w996675 : w704127 ρ ψ a y z t e ∧ w989857 R D y t
  sz : m ≤ R ∧ (∀ i, w599178 R (ρ i)) ∧ w599178 R ψ ∧ w599178 R a ∧ w943200 R z ∧ ∀ i, w599178 R (e i)
  sub : ∀ i, ∃ H φ c y' t', w538744 R D (t i) H φ c ∧ w989857 R H y' t' ∧ ∀ j, ∃ H' φ' c' e', w538744 R H (t' j) H' φ' c' ∧ e' * e i = e' ∧
    (∀ b ∈ w697109 ρ a φ, b * w871141 e' = w871141 e' * b) ∧ w938946 R ρ ψ a (w039537 φ y' + c) (φ * φ') e'
variable (D)
def w230289 (y : w295602 D.n ℝ) (t : Fin 2 → w427199 D.n ℚ) : Prop := ∃ m ρ ψ a z e, w413502 (m := m) R ρ ψ a y z t e
def v782114 : Prop := ∃ y t, w230289 R D y t
end
variable (F : Sc)

def w013658 : Prop := ∀ R (σ τ : Type) [Fintype σ] (M : Matrix τ σ ℂ) (b : τ → ℂ) (E : w559729), w524132 R → Fintype.card σ ≤ R → w943200 R M → w734571 R b →
  ((∀ i, b i ∈ E ∧ ∀ j, M i j ∈ E) → (∀ x, M *ᵥ x = 0 → x ∈ Submodule.span ℂ {y | M *ᵥ y = 0 ∧ w734571 (F R) y ∧ ∀ j, y j ∈ E}) ∧
    ∀ x, M *ᵥ x = b → ∃ y, M *ᵥ y = b ∧ w734571 (F R) y ∧ ∀ j, y j ∈ E) ∧
  ∀ x : σ → ℚ, M *ᵥ (fun j => (x j : ℂ)) = b → ∃ y : σ → ℚ, M *ᵥ (fun j => (y j : ℂ)) = b ∧ w734571 (F R) y
def w744042 : Prop := ∀ (D : w063846) R (U V : w508236 D.n), w812906 R D.L → (v015092 U ≤ Submodule.span ℂ {x ∈ v015092 U | w734571 R x} → w496833 (F R) U) ∧
  ((∀ x, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) → w496833 (F R) U) ∧ (∀ y, D.w296332 y → w734571 R y → w496833 (F R) (D.v804134 y)) ∧ (w496833 R U → (w496833 R V → w496833 (F R) (U ⊓ V)) ∧
    w496833 (F R) (D.w481399 U) ∧ w496833 (F R) (D.w107538 U) ∧ (∀ N, D.v699124 U N → ∃ N' ≤ F R, D.v699124 U N') ∧ (∀ y, D.w668408 U y → U ≤ D.w481399 U → w734571 (F R) y) ∧
    ∃ (m : ℕ) (φ : Matrix (Fin D.n) (Fin m) ℤ), φ.rank = m ∧ w943200 (F R) φ ∧ ∀ x, w684624 x ∈ U ↔ ∃ y, x = φ *ᵥ y)
def w243048 : Prop := ∀ (D : w063846) R k N (j : w295602 D.n ℚ →ₗ[ℚ] w427199 k ℂ) (v : Fin N → w295602 D.n ℚ), w524132 R → k ≤ R → N ≤ R → Function.Injective j →
  (∀ x y, j (ad D.L ℚ x *ᵥ y) = j x * j y - j y * j x) → ⊤ ≤ Submodule.span ℚ (Set.range v) → (∀ a, w943200 R (j (v a))) →
  let Λ := Submodule.span ℤ (Set.range v)
  ∃ (D' : w063846) (β : _) (β' : _), D'.v463352 D β ∧ D.v463352 D' β' ∧ β * β' = 1 ∧ w039537 β D'.y₀ = D.y₀ ∧ w812906 (F R) D'.L ∧
    (∀ x, w943200 R (j x) → w734571 (F R) (β' *ᵥ x)) ∧ (∀ i, w943200 (F R) (j (β *ᵥ Pi.single i 1))) ∧
    ((∀ x ∈ Λ, ∀ y ∈ Λ, ad D.L ℚ x *ᵥ y ∈ Λ) → ∀ x, x ∈ Λ ↔ ∃ z, x = β *ᵥ w684624 z)
def w432984 : Prop := ∀ (D D' : w063846) β J E r (A : w290879 r) U (P : w290982 D.L J E A U), D.v463352 D' β →
  ∃ P' : w290982 D'.L (w039537 β J) E A (U.map β.mulVecLin), P'.μ = P.μ ∧ (P.v359527 → P'.v359527) ∧ ∀ i, P'.e i = w871141 β *ᵥ P.e i ∧ P'.f i = w871141 β *ᵥ P.f i

def w785210 : Prop := ∀ (D : w063846) R J E r (A : w290879 r) U (P : w290982 D.L J E A U), w812906 R D.L → J ∈ D.X → w296332 E → w467740 R P →
  r ≤ D.n ∧ w734571 (F R) P.c ∧ w496833 (F R) U ∧ (J ∈ w398963 U → w734571 (F R) J)
def w007165 : Prop := ∀ (D : w063846) R J E r (A : w290879 r) U (P : w290982 D.L J E A U) 𝔱 E₀, w812906 R D.L → D.w668408 𝔱 J → D.w481399 𝔱 = 𝔱 → w496833 R 𝔱 → v785579 R E₀ →
  (∀ a ∈ 𝔱, ∀ i, ∃ l ∈ E₀, ad D.L ℂ (v337716 (w729349 a)) *ᵥ P.e i = l • P.e i) →
  ∃ P' : w290982 D.L J E₀ A U, w467740 (F R) P' ∧ P'.μ = P.μ ∧ ∀ i, ∃ l : ℂ, P'.e i = l • P.e i ∧ P.f i = l • P'.f i
def w243879 : Prop := ∀ (D : w063846) R, w224615 D R → Top.w976102 D → (∃ 𝔱, w545581 (F R) D D.y₀ 𝔱) ∧ (∀ 𝔱, w933418.w524132 D D.y₀ 𝔱 → w545581 (F R) D D.y₀ 𝔱) ∧
  (∃ E, w179994 (F R) D E v930451.v783589) ∧ ∀ E (p : v930451 D E), p.v783589 → 0 < D.n → w179994 (F R) D E v930451.v783589
def w390190 : Prop := ∀ (D : w063846) R, w224615 D R → w580425 (F R) (· ∈ D.X)
def w804198 : Prop := ∀ (D : w063846) R (O : Set (w295602 D.n ℝ)), w224615 D R → IsOpen O → w580425 R (· ∈ O) → (O ∩ D.X).Nonempty →
  ∃ y ∈ O, ∃ 𝔱, D.w668408 𝔱 y ∧ D.w481399 𝔱 = 𝔱 ∧ w496833 (F R) 𝔱 ∧ w734571 (F R) y
def w763747 : Prop := ∀ (D : w063846) R, w224615 D R → Lie.v114827 D.L → ∃ J ∈ D.X, ∃ E r A, w296332 E ∧ ∃ P : w290982 D.L J E (r := r) A ⊤,
  (∀ σ, w301072 A (P.μ σ)) ∧ w467740 (F R) P ∧ w734571 (F R) J
def w335149 (Q : ∀ (D : w063846) (E : w559729) {r : ℕ} (A : w290879 r), w290982 D.L D.y₀ E A ⊤ → ℕ → Prop) : Prop :=
  ∀ (D : w063846) E r (A : w290879 r) (P : w290982 D.L D.y₀ E A ⊤) R, w224615 D R → w296332 E → w467740 R P → Q D E A P R
def w018890 : Prop := w335149 fun D E _ A P R => P.v359527 → ∀ (σ₀ : w509195) i, ∃ J ∈ D.X, ∃ P' : w290982 D.L J E A ⊤, P'.v359527 ∧ w467740 (F R) P' ∧ w734571 (F R) J ∧
  (∀ j, P'.μ σ₀ j = P.μ σ₀ j - A j i * P.μ σ₀ i) ∧ ∀ σ, ¬ LT.A.v921748 E σ σ₀ → P'.μ σ = P.μ σ
def w042696 : Prop := w335149 fun D E r A P R => P.v359527 → ∀ μ : w509195 → Fin r → ℤ, (∀ σ, w464435 A (P.μ σ) (μ σ)) →
  (∀ σ σ', (∀ a ∈ E, σ' a = star (σ a)) → μ σ' = -μ σ) → ∃ J ∈ D.X, ∃ P' : w290982 D.L J E A ⊤, P'.v359527 ∧ P'.μ = μ ∧ w467740 (F R) P' ∧ w734571 (F R) J
def w274480 : Prop := ∀ F, w265480 F → w018890 F → w042696 (v023688 (w733626 F))
def w745613 : Prop := w335149 fun D E' _ A P' R => ∀ E, w296332 E → E' ≤ E → v785579 R E → ∃ (D' : w063846) (φ : Matrix (Fin D'.n) (Fin D.n) ℤ), w224615 D' (F R) ∧
  w943200 (F R) φ ∧ v200799 D'.L D.L φ ∧ D'.y₀ = w041377 φ *ᵥ D.y₀ ∧
  (⊤ ≤ Submodule.span ℚ {v | ∃ ω ∈ W.w137743 D', ∃ x, v = ω *ᵥ φ.map (Int.cast : ℤ → ℚ) *ᵥ x}) ∧
  ∃ P : w290982 D'.L D'.y₀ E A ⊤, P.v359527 ∧ P.μ = P'.μ ∧ w467740 (F R) P
def w916794 : Prop := w335149 fun D E r A P R => Lie.Ab A (Set.range P.μ) → ∃ s : Finset (Fin r → ℤ), s.Nonempty ∧ ∃ Q : LT.M.v208099 D.L D.y₀ E s, w413510 (F R) Q
def w950166 : Prop := w335149 fun D E _ A P R => D.y₀ ≠ 0 → Lie.Ab A (Set.range P.μ) → ∃ D' α, w925012 D D' α 0 ∧ w599178 (F R) α ∧ w179994 (F R) D' E fun _ => True
def w696546 : Prop := w335149 fun D _ _ A P R => D.y₀ = 0 ∨ Lie.Ab A (Set.range P.μ) → ∃ g ≤ F R, ∃ m ≤ F R, ∃ c : w174642.v748001 D.L D.y₀ g m,
  (∀ i, w599178 (F R) (c.ρ i)) ∧ (∀ i, w599178 (F R) (c.z i)) ∧ w734571 (F R) c.t

def w456900 : Prop := ∀ (D H : w063846) R (φ : Matrix (Fin D.n) (Fin H.n) ℚ) y, w812906 R D.L → φ.rank = H.n →
  (∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) → w496833 R (LinearMap.range φ.mulVecLin) → w734571 R y → ad D.L ℝ (y - w039537 φ H.y₀) * w343542 φ = 0 →
  ∃ (H' : w063846) (β : _) (φ' : Matrix (Fin D.n) (Fin H'.n) ℤ), H'.v463352 H β ∧ w039537 β H'.y₀ = H.y₀ ∧ w224615 H' (F R) ∧ w943200 (F R) φ' ∧
    φ'.map (Int.cast : ℤ → ℚ) = φ * β ∧ ∀ x, w684624 x ∈ LinearMap.range φ.mulVecLin ↔ ∃ z, x = φ' *ᵥ z
def w024916 : Prop := ∀ (D : w063846) R, w224615 D R → ∃ m ≤ F R, ∃ (H : Fin m → w063846) (π : ∀ j, Matrix (Fin (H j).n) (Fin D.n) ℚ),
  (∀ j, Lie.v114827 (H j).L ∧ (H j).y₀ ≠ 0 ∧ D.Hom (H j) (π j) ∧ (π j).rank = (H j).n ∧ w224615 (H j) (F R) ∧ w599178 (F R) (π j)) ∧
    ∀ x, (∀ j, π j *ᵥ x = 0) → ∀ y ∈ D.X, ad D.L ℝ y *ᵥ w729349 x = 0
def w956105 : Prop := ∀ R m (H : Fin m → w063846), w524132 R → m ≤ R → (∀ j, w224615 (H j) R) → ∃ (D : w063846) (ι : ∀ j, Matrix (Fin D.n) (Fin (H j).n) ℚ),
  w224615 D (F R) ∧ (∀ j, w599178 (F R) (ι j)) ∧ D.y₀ = ∑ j, w343542 (ι j) *ᵥ (H j).y₀ ∧
  (∀ j x, ι j * ad (H j).L ℚ x = ad D.L ℚ (ι j *ᵥ x) * ι j ∧ ∀ i, i ≠ j → ad D.L ℚ (ι j *ᵥ x) * ι i = 0) ∧
  Function.Bijective (fun x : ∀ j, w295602 (H j).n ℚ => ∑ j, ι j *ᵥ x j) ∧
  (∀ y : ∀ j, w295602 (H j).n ℝ, ∑ j, w343542 (ι j) *ᵥ y j ∈ D.X ↔ ∀ j, y j ∈ (H j).X) ∧
  ∀ E, w296332 E → (∀ j, ∃ p : v930451 (H j) E, p.v783589) → ∃ p : v930451 D E, p.v783589
def w710439 : Prop := ∀ R (s : Finset w559729) n, w524132 R → n ≤ R → (∀ E ∈ s, w296332 E ∧ v785579 R E) → ∃ r ≤ F R, ∃ E, r.Prime ∧ 3 < r ∧ w296332 E ∧ v785579 (F R) E ∧
  w565168 r n E ∧ ∀ E' ∈ s, E' ≤ E ∧ n * Module.finrank ℚ E' ≤ Module.finrank ℚ E
def w009005 : Prop := ∀ (D : w063846) R, w224615 D R → ∃ D' α z U₀, w925012 D D' α z ∧ w488272 (F R) D' U₀ ∧ w599178 (F R) α ∧ w734571 (F R) z ∧
  ∀ y ∈ D.X, w343542 α *ᵥ y + z ∈ w398963 U₀
def w410345 : Prop := ∀ F, w265480 F → w785210 F → w243879 F → w763747 F → w042696 F → w745613 F → w950166 F → w456900 F → w024916 F → w956105 F → w710439 F → w009005 (w733626 F)
def w356848 : Prop := ∀ (D : w063846) R, v699051 D → w926680.w524132 D → w472791 R D → ∃ y t m ϱ ψ a z e, w413502 (D := D) (m := m) (F R) ϱ ψ a y z t e ∧
  (w093127 ψ * NormedSpace.exp ((Real.pi / 2) • w441269.w399938 ϱ z y)).PosDef ∧ ∃ q : ℚ, 0 < q ∧ w123946 (F R) q ∧ ∀ i, ∀ y ∈ D.X, w039537 (t i) y = y →
    ∀ v ∈ D.pp y, w039537 (t i) v = v → ((∑ k, v k • w093127 (ϱ k)) ^ 2 * w093127 (e i)).trace = q * (v ⬝ᵥ w825663 D.L ℝ *ᵥ v)
def w262491 : Prop := ∀ (D₁ : w063846) R, w224615 D₁ R → v699051 D₁ → (¬ ∃ g m, Nonempty (w174642.v748001 D₁.L D₁.y₀ g m)) →
  ∃ (D : w063846) (ι : Matrix (Fin D.n) (Fin D₁.n) ℚ), ∃ X ≤ F R, w488272 (F R) D (LinearMap.range ι.mulVecLin) ∧ v782114 (F R) D ∧ w748115 D₁ D ι 1 X ∧ w599178 (F R) ι
def w121923 : Prop := ∀ F, w265480 F → w763747 F → w042696 F → w745613 F → w710439 F → w356848 F → w262491 (w733626 F)
def w659548 : Prop := ∀ R D U₀, w488272 R D U₀ → ∃ r₀ ≤ R, ∃ _ : Fact r₀.Prime, 2 < r₀ ∧ ∀ y ∈ D.X, y ∈ w398963 U₀ → w306800.w943200 D r₀ y

def w909851 : Prop := ∀ D c 𝔱 R, w545581 R D c 𝔱 → (∀ U, w933418.w014786 c 𝔱 U → w496833 (F R) U) ∧ {U | w933418.w014786 c 𝔱 U}.ncard ≤ F R ∧
  ∃ e : Module.Basis (Fin D.n) ℂ (w295602 D.n ℂ), (∀ i, w734571 (F R) (e i)) ∧ ∀ i, (∀ h ∈ v015092 𝔱, ∃ l : ℂ, ad D.L ℂ h *ᵥ e i = l • e i) ∧
    ∀ g : w427199 D.n ℂ, (∀ x, g * ad D.L ℂ x = ad D.L ℂ (g *ᵥ x) * g) → (∀ h ∈ v015092 𝔱, g *ᵥ h = h) → ∃ l : ℂ, g *ᵥ e i = l • e i
end w399838.w424436
