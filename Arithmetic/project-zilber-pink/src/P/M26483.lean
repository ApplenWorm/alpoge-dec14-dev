import P.M75305

set_option autoImplicit false
noncomputable section
namespace w581521.H
open Matrix Complex MvPolynomial w581521.w063846 Filter Topology Metric
open w810138.w250134 (w455416 w377109 v436134 val w059768 w357067 w418758 IC v827334 v405171 v795985)
open w810138.w527224 (v074912 w965520 w022443 w617739 w046834 v163401 w688599 w364621 v132272 w521768)
open w810138.w468798 (v017302)
open w810138.F (v343061)
open w581521.v783488 (w207321 w122178 w052118 v996760 w925139 w468274 w177209 w467740 w541248)
variable (D : w063846)
def Eqv (κ : ℝ) (y y' : w295602 D.n ℝ) : Prop := ∀ x, x ⬝ᵥ D.w569409 y' *ᵥ x ≤ κ * (x ⬝ᵥ D.w569409 y *ᵥ x) ∧ x ⬝ᵥ D.w569409 y *ᵥ x ≤ κ * (x ⬝ᵥ D.w569409 y' *ᵥ x)
def w261936 (U : w508236 D.n) (y : w295602 D.n ℝ) : Prop := D.w668408 U y ∧ ∀ x ∈ U, ∀ x' ∈ U, ad D.L ℚ x *ᵥ x' ∈ D.v804134 y
def v721114 (y : w295602 D.n ℝ) (Y : ℝ) : Prop := ∃ (U : w508236 D.n) (X : ℕ), U ≠ ⊥ ∧ D.v970510 U y ∧ U ≤ D.v804134 y ∧ D.v699124 U X ∧ (X : ℝ) ≤ Y
def w977758 (β : ℂ → w295602 D.n ℝ) (b : w295602 D.n ℝ) : Prop := b ∈ D.X ∧ Tendsto (fun y : ℝ => β (y * I)) atTop (𝓝 b)
def w470272 (β : ℂ → w295602 D.n ℝ) : Prop := ∃ B : ℝ, ∃ᶠ y : ℝ in atTop, ∃ γ ∈ D.w499190 3, ‖v089970 γ (β (y * I))‖ ≤ B
structure w682678 (g : w207321) where
  pt : Bool → w541248 g → w295602 D.n ℝ
  ρ : Bool → w467740 g →* D.w499190 3
  mem : ∀ j, ∀ v ∈ g.X, pt j v ∈ D.X ∧ ∀ γ, pt j (w177209 γ v) = v089970 (ρ j γ).1 (pt j v)
  w464246 : ∀ j, AnalyticOnNhd ℂ (fun v => D.co D.y₀ (pt j v)) g.X
variable {D} {g : w207321}
def w080832 {d e : Type} (X : ℝ) (S : Set (w052118 g d e)) (Γ : Subgroup (w467740 g)) : Prop :=
  ∀ w, ∃ T : Finset (v996760 g e), (T.card : ℝ) ≤ X ∧ (∀ q ∈ T, (w, q) ∈ S) ∧ ∀ q, (w, q) ∈ S → ∃ γ ∈ Γ, w468274 γ q ∈ T
def v782116 {d e : Type} [Fintype e] (S : Set (w052118 g (Option d) e)) (r : ℝ) (y : d → ℂ) (β : ℂ → v996760 g e) : Prop :=
  AnalyticOnNhd ℂ β v017302 ∧ ∀ u ∈ v017302, (w617739 r y u, β u) ∈ S
def w864335 {d e : Type} (R : w682678 D g) (c₀ : ℕ) (X : ℝ) (S : Set (w052118 g d e)) : Prop := ∀ Z : ℝ, 0 ≤ Z → ∀ p ∈ S, w022443 Z p.1 →
  (∃ N, D.w632472 (R.pt false p.2.1) N ∧ (N : ℝ) ≤ (X + Z) ^ c₀) ∧ ∃ γ ∈ D.w499190 3, ‖v089970 γ (R.pt false p.2.1)‖ ≤ Real.exp ((X + Z) ^ c₀)
structure w482298 {d e : Type} [Fintype e] (R : w682678 D g) (h : MvPolynomial (Option d) ℂ) (S : Set (w052118 g (Option d) e))
    (Γ : Subgroup (w467740 g)) (X r : ℝ) (y : d → ℂ) (n : ℕ) (β : Fin n → ℂ → v996760 g e) (w443008 : Fin n → ℕ) (T : Fin n → Γ) : Prop where
  ind : AlgebraicIndependent ℚ y
  pos : 0 < r
  ne : ∀ u ∈ v017302, eval (w617739 r y u) h ≠ 0
  card : (n : ℝ) ≤ X
  w059037 : ∀ i, v782116 S r y (β i)
  all : ∀ β', v782116 S r y β' → ∃ i, ∃ γ ∈ Γ, ∀ u ∈ v017302, β' u = w468274 γ (β i u)
  w668957 : ∀ u ∈ v017302, ∀ q, (w617739 r y u, q) ∈ S → ∃ β', v782116 S r y β' ∧ β' u = q
  w443008 : ∀ i, 0 < w443008 i ∧ (w443008 i : ℝ) ≤ X ∧ ∀ u ∈ v017302, β i (u + w443008 i) = w468274 (T i).1 (β i u)
  w317477 : ∀ i j, IsNilpotent ((R.ρ j (T i)).1.1 - 1)
  lim : ∀ i j, R.ρ j (T i) = 1 → ∃ b, w977758 D (fun u => R.pt j (β i u).1) b
  w560378 : ∀ i j, w470272 D (fun u => R.pt j (β i u).1) → R.ρ j (T i) = 1
def lam (R : w682678 D g) (l : ℕ) (v v' : w427199 D.n (ZMod l)) (κ : D.w499190 3) (T γ : w467740 g) : Bool → Prop
  | true => w293067 l (R.ρ true γ * κ * (R.ρ false γ)⁻¹).1.1 * v = v' * w293067 l (R.ρ true γ * κ * (R.ρ false γ)⁻¹).1.1
  | false => Commute (w293067 l (R.ρ false (γ * T * γ⁻¹)).1.1) v
def w797647 : Prop := ∀ (D : w063846) (c₀ : ℕ) (d : Type) [Fintype d], ∃ c : ℕ, ∀ (g : w207321) (R : w682678 D g) (e : Type) [Fintype e] (X : ℝ)
  (h : MvPolynomial (Option d) ℤ) (S : Set (w052118 g (Option d) e)) (Γ : Subgroup (w467740 g)), 2 ≤ X → v074912 X h →
  MvPolynomial.X none ∣ h → w925139 (w965520 h) S Γ → IsConnected S → (∀ γ ∈ Γ, ∀ j, w217210 4 (R.ρ j γ).1.1 1) → w080832 X S Γ →
  w864335 R c₀ X S → ∃ r y n β w443008 T, w482298 R (w965520 h) S Γ X r y n β w443008 T ∧
    ∀ s ∈ S, ∀ U (N : ℕ) v (K : ℕ) (κ : Fin n → D.w499190 3), w261936 D U (R.pt false s.2.1) → D.v547096 U N v → (N : ℝ) ≤ Real.exp X →
      v721114 D (R.pt false s.2.1) (X ^ c) ∨ ∃ w219439 : ℕ, 0 < w219439 ∧ (w219439 : ℝ) ≤ Real.exp ((X + K) ^ c) ∧
        ∀ l : ℕ, l.Prime → ¬ l ∣ w219439 → ∀ i v',
          ((∃ b, w977758 D (fun u => R.pt false (β i u).1) b ∧ w977758 D (fun u => R.pt true (β i u).1) (v089970 (κ i).1 b)) →
            R.pt true s.2.1 ≠ v089970 (κ i).1 (R.pt false s.2.1) → w046834 K c fun γ : Γ => lam R l (w293067 l v) v' (κ i) (T i) γ true) ∧
          (R.ρ false (T i) ≠ 1 → w046834 K c fun γ : Γ => lam R l (w293067 l v) v' (κ i) (T i) γ false)

variable (C : D.v410370) {m n : ℕ}
structure v167553 (m : ℕ) where
  (z ζ : Fin m)
  χ : Bool → Fin m
  u : Bool → Fin (C.r 3) → Fin m
  ρ : Fin (C.r 3) → Fin m
  μ : Finset (Fin (C.r 3)) → Fin m
  c₀ : Fin (C.r 3)
  t : Bool
variable {C} (I : v167553 C m)
def Is {F : Type} [CommRing F] (X : ℕ) (ξ : Fin m → F) : Prop :=
  (∃ T ∈ C.𝒯 3, ∃ A ≤ X, (I.t → A = 0) ∧ ∀ j, ξ (I.χ j) * ∏ c ∈ T, ξ (I.u j c) = ξ I.z ^ A) ∧
  (I.t → (∃ c, ξ I.z = ξ (I.u false c) - ξ (I.u true c)) ∧ ∀ c, ξ (I.u false c) - ξ (I.u true c) = ξ I.z * ξ (I.ρ c)) ∧
  (¬ I.t → ∀ T ∈ C.𝒯 3, ∏ c ∈ T, ξ (I.u false c) = ξ I.z * ξ (I.μ T))
def w588642 (ζ : ℂ) (x : Bool → w295602 D.n ℝ) (ξ : Fin m → ℂ) : Prop := ξ I.ζ = ζ ∧
  ∀ j, x j ∈ D.X ∧ C.θ 3 (x j) I.c₀ ≠ 0 ∧ ∀ c, ξ (I.u j c) = v343061 (C.θ 3) I.c₀ (x j) c
section
variable {ζ : ℂ} {m₀ l Y : ℕ} (Λ : w046264 C ζ m₀ l Y) (v v' : w427199 D.n (ZMod l)) {F : Type} [Field F]
abbrev w046264.A := Fin m₀ × Fin Λ.k
def v667774 (U : Bool → Λ.A → F) (O : ValuationSubring F) (g : Λ.G) : Prop := ∀ a, O.valuation (U false a - Λ.w731930 g (U true) a) < 1
def w145145 (g : Λ.G) : Prop := ∃ E, ¬ l ∣ E ∧ Commute (Λ.red g ^ E) v
def w140390 {A : Type} (ξ : Fin m → F) (U U' : A → F) (O : ValuationSubring F) : Prop := ∀ P Q : MvPolynomial (Fin m ⊕ A) ℤ,
  (aeval (Sum.elim ξ U) P = 0 ↔ aeval (Sum.elim ξ U') P = 0) ∧ (aeval (Sum.elim ξ U) P / aeval (Sum.elim ξ U) Q ∈ O →
    O.valuation (aeval (Sum.elim ξ U') P / aeval (Sum.elim ξ U') Q - aeval (Sum.elim ξ U) P / aeval (Sum.elim ξ U) Q) < 1)
def v747052 (ξ : Fin m → F) (U : Bool → Λ.A → F) (O : ValuationSubring F) : Bool → Prop
  | true => ∃ g, v667774 Λ U O g ∧ Λ.red g * v = v' * Λ.red g
  | false => ∀ g, w140390 ξ (U false) (Λ.w731930 g (U false)) O → w145145 Λ v g
structure w892023 (L : Type) [Field L] where
  U : Bool → Λ.A → L
  j : L →+* ℂ
  x : Bool → w295602 D.n ℝ
variable {Λ} {L : Type} [Field L] [CharZero L]
def w892023.w186797 (G : w892023 Λ L) (φ : L → ℂ) (x : Bool → w295602 D.n ℝ) : Prop := ∀ j a, φ (G.U j a) = Λ.U I.c₀ (x j) a
def w892023.v364617 (G : w892023 Λ L) (ξ : Fin m → L) : Prop := w588642 I ζ G.x (fun i => G.j (ξ i)) ∧ G.w186797 I G.j G.x
def w892023.K (G : w892023 Λ L) (T : Fin (n + 1) → L) (ξ : Fin m → L) : IntermediateField (v436134 T) L :=
  IntermediateField.adjoin (v436134 T) (Set.range ξ ∪ Set.range (G.U false) ∪ Set.range (G.U true))
variable (Λ)
def w902096 (P : ℕ) (x : Bool → w295602 D.n ℝ) (S : Fin m → ℂ) (w : ValuationSubring ℂ) : Bool → Prop
  | true => ∀ g, v667774 Λ (fun j => Λ.U I.c₀ (x j)) w g → Λ.red g * v = v' * Λ.red g
  | false => ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (ξ : Fin m → L) (G : w892023 Λ L) (ev : IC (Set.range ξ) →+* ℂ),
      G.v364617 I ξ → G.w186797 I (val ev) x → (∀ i, val ev (ξ i) = S i) →
      (∀ f : MvPolynomial (Fin m) ℤ, w418758 f P (2 ^ P) → aeval S f = 0 → aeval ξ f = 0) → ∃ s : Finset (IC (Set.range ξ)),
        ∀ (τ : L ≃+* L) g, (∀ i, τ (ξ i) = ξ i) → (∀ a ∈ s, w.valuation (val ev (τ a - a)) < 1) →
          (∀ a, τ (G.U false a) = Λ.w731930 g (G.U false) a) → w145145 Λ v g
structure w704127 (ζ : ℂ) (x : Bool → w295602 D.n ℝ) (S : Fin m → ℂ) (X Z : ℕ) (T : Fin (n + 1) → L) (ξ : Fin m → L)
    (ev : w377109 T →+* ℂ) (N : ℕ) : Prop where
  two : 2 ≤ X
  mod : v827334 S X Z T ξ ev N
  div : ∃ Q : MvPolynomial (Fin m) ℤ, w418758 Q X (2 ^ X) ∧ T 0 = ξ I.z * aeval ξ Q
  loc : w588642 I ζ x S
  ty : Is I X ξ
end
def w988602 (C : D.v410370) : Prop := ∃ c : ℕ, ∀ y k η, C.w231743 k y → C.v489348 k y η →
  ∃ N, D.w632472 y N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
def w249175 : Prop := w608355 fun D C ζ => ∀ m n, w988602 C → ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
  (I : v167553 C m) x S X Z (T : Fin (n + 1) → L) ξ ev N U N₀ v (K : ℕ), w704127 I ζ x S X Z T ξ ev N → X ^ c ≤ Z →
  w261936 D U (x false) → D.v547096 U N₀ v → N₀ ≤ 2 ^ X →
  v721114 D (x false) (X ^ c) ∨ ∃ (J : MvPolynomial (Fin (n + 1)) ℤ) (w219439 : ℕ), ¬ MvPolynomial.X 0 ∣ J ∧ J.totalDegree ≤ X ^ c ∧
    0 < w219439 ∧ w219439 ≤ 2 ^ (X + K) ^ c ∧ ∀ m₀ l Y (Λ : w046264 C ζ m₀ l Y), l.Prime → ¬ l ∣ w219439 → 2 ≤ Y →
    ∃ (G : w892023 Λ L) (w521630 : w377109 T →+* ℂ) (O : ValuationSubring L), w704127 I ζ x S X Z T ξ w521630 N ∧ G.v364617 I ξ ∧ G.w186797 I (val w521630) x ∧
      v405171 T (G.K T ξ) (T 0 * aeval T J) ∧ w810138.w250134.Over (w059768 T) (MvPolynomial.X 0) O ∧
      (I.t → ∀ σ : L ≃ₐ[v436134 T] L, O.valuation (σ (ξ I.z)) < 1 → ∃ g, v667774 Λ G.U (w810138.w527224.v132842 O σ) g) ∧
      ∀ v', ∃ B : Finset (G.K T ξ →ₐ[v436134 T] L), B.card * K ≤ c * Module.finrank (v436134 T) (G.K T ξ) ∧ v795985 O B ∧
        ∀ σ : L ≃ₐ[v436134 T] L, O.valuation (σ (ξ I.z)) < 1 → v747052 Λ (w293067 l v) v' ξ G.U (w810138.w527224.v132842 O σ) I.t → v163401 (G.K T ξ) σ ∈ B
def w806987 (ζ : ℂ) (m₀ c₁ P : ℕ) (x : Bool → w295602 D.n ℝ) {k : w870640} (y : Fin m → k) (v : w427199 D.n ℤ) (𝒬 : Finset ℕ)
    (w : ℕ → ValuationSubring k) : Prop :=
  (∀ p ∈ 𝒬, p.Prime ∧ (w p).valuation (p : k) < 1 ∧ (∀ i, y i ∈ w p) ∧ (w p).valuation (y I.z) < 1) ∧
  ∀ l Y (Λ : w046264 C ζ m₀ l Y), l.Prime → P < l → 2 ≤ Y → ∃ (N₁ : ℕ) (v' : _), 0 < N₁ ∧ N₁ ≤ 2 ^ (P + Y) ^ c₁ ∧ ∀ p ∈ 𝒬, ¬ p ∣ N₁ →
    ∀ O : ValuationSubring ℂ, O.comap (algebraMap k ℂ) = w p → w902096 I Λ (w293067 l v) v' P x (fun i => y i) O I.t
def w447711 : Prop := w608355 fun D C ζ => ∀ m₀ m c₁, w988602 C → w790695 C ζ m₀ → ∃ c : ℕ, ∀ (I : v167553 C m) x (k : w870640) [NumberField k]
  (y : Fin m → k) U (N P : ℕ) v 𝒬 w, w588642 I ζ x (fun i => y i) → Is I P y → y I.z ≠ 0 → w261936 D U (x false) → D.v547096 U N v →
  2 ≤ P → Module.finrank ℚ k ≤ P → N ≤ 2 ^ P → w806987 I ζ m₀ c₁ P x y v 𝒬 w →
  v721114 D (x false) (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y) / P + P ^ c
end w581521.H
