import P.M26483

set_option autoImplicit false
noncomputable section
namespace w581521.H
open Matrix Complex MvPolynomial w581521.w063846 Filter Topology Metric NumberField
open w810138.w250134 (w455416 w377109 v436134 val w059768 w357067 w418758 v827334 v405171)
open w810138.w527224 (v074912 w965520 w617739 w688599 w364621 v132272 w521768 w849500 w383030 v166931)
open w810138.w468798 (v017302)
open w810138.F (v343061)
open w581521.v783488 (w207321 w052118 v996760 w925139 w468274 w467740)
def w607295 : Prop := ∀ D : w063846, ∃ c : ℕ, ∀ (β : ℂ → w295602 D.n ℝ) z (R : ℝ), Set.MapsTo β (ball z R) D.X →
  AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) (ball z R) → ∀ t ∈ ball z R, Eqv D ((R / (R - ‖t - z‖)) ^ c) (β z) (β t)
def w847444 : Prop := ∀ (D : w063846) (g : w207321) (R : w682678 D g) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (w052118 g d e)) Γ j, w925139 h S Γ → IsConnected S →
    ∃ U, v783488.v174850 D ((fun p => R.pt j p.2.1) '' S) ((fun γ => (R.ρ j γ).1) '' Γ) U
def w660895 : Prop := ∀ D : w063846, ∃ c : ℕ, ∀ U V y N, D.w496948 U y → D.w496948 V y → V ≤ U → (∀ x ∈ U, ∀ x' ∈ V, ad D.L ℚ x *ᵥ x' ∈ V) →
  D.w107538 V = V → D.v699124 U N → ∃ N' ≤ (N + 2) ^ c, D.v699124 V N'
variable {D : w063846} {C : D.v410370} {m n : ℕ} (I : v167553 C m) {L : Type} [Field L] [CharZero L] {g : w207321}
abbrev w355979 (g : w207321) (n m : ℕ) := w052118 g (Option (Fin n)) (Fin m)
structure w310941 (ζ : ℂ) (T : Fin (n + 1) → L) (ξ : Fin m → L) (Y : ℕ) (J : MvPolynomial (Fin (n + 1)) ℤ) (R : w682678 D g)
    (S : Set (w355979 g n m)) (Γ : Subgroup (w467740 g)) : Prop where
  bas : IsTranscendenceBasis ℚ T ∧ ∀ i, ξ i ∈ w377109 T
  nd : ¬ X 0 ∣ J ∧ v074912 Y (v132272 J) ∧ J.totalDegree ≤ Y
  w511153 : w925139 (w965520 (v132272 J)) S Γ ∧ IsConnected S ∧ w080832 Y S Γ ∧ ∀ γ ∈ Γ, ∀ j, w217210 4 (R.ρ j γ).1.1 1
  w715738 : ∀ p ∈ S, w588642 I ζ (R.pt · p.2.1) p.2.2 ∧ ∃ φ : w377109 T →+* ℂ, p.1 = w364621 (fun i => val φ (T i)) ∧ ∀ i, p.2.2 i = val φ (ξ i)
  sep : ∀ (σ : L ≃ₐ[v436134 T] L) i, σ (ξ i) ≠ ξ i → ∃ b ∈ w377109 T, ∃ k : ℕ, (σ (ξ i) - ξ i) * b = (T 0 * w059768 T J) ^ k
def w484119 {ζ m₀ l Y} {Λ : w046264 C ζ m₀ l Y} (G : w892023 Λ L) (T : Fin (n + 1) → L) (ξ : Fin m → L) (R : w682678 D g) (φ : L → ℂ) (p : w355979 g n m) :
    Prop := p.1 = w364621 (fun i => φ (T i)) ∧ (∀ i, p.2.2 i = φ (ξ i)) ∧ G.w186797 I φ (R.pt · p.2.1)
def w280016 (P : ∀ (D : w063846) (C : D.v410370) (_ : ℂ) (m n : ℕ) (L : Type) [Field L] [CharZero L],
    v167553 C m → (Fin (n + 1) → L) → (Fin m → L) → ℕ → Prop) : Prop := w608355 fun D C ζ => ∀ m n, w988602 C → ∃ c : ℕ,
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] I T ξ, P D C ζ m n L I T ξ c
def w878357 : Prop := ∀ (D : w063846) (C : D.v410370), ∃ c : ℝ, ∀ y ∈ D.X, ∀ Y : ℝ, 0 ≤ Y → Real.exp (-Y) ≤ w987572 D (C.θ 3) (C.𝒯 3) y →
  ∃ γ ∈ D.w499190 3, ‖v089970 γ y‖ ≤ c * (1 + Y)
def w334258 : Prop := w608355 fun D C ζ => ∀ (σ : ℂ ≃+* ℂ) c₀, ∀ x ∈ D.X, ∀ x' ∈ D.X, C.θ 3 x c₀ ≠ 0 → σ ζ = ζ →
  (∀ c, σ (v343061 (C.θ 3) c₀ x c) = v343061 (C.θ 3) c₀ x' c) → ∃ u, C.w180751 σ x x' u
def w696546 : Prop := w280016 fun D _ ζ _ _ _ _ _ I T ξ c => ∀ x S X Z ev N, w704127 I ζ x S X Z T ξ ev N → X ^ c ≤ Z → ∃ (g : w207321) (R : w682678 D g),
  ∃ J 𝒮 Γ, w310941 I ζ T ξ (X ^ c) J R 𝒮 Γ ∧ ∃ p ∈ 𝒮, p.1 = w364621 (fun i => val ev (T i)) ∧ (R.pt · p.2.1) = x ∧ p.2.2 = S
def w837616 : Prop := w280016 fun D _ ζ _ _ _ _ _ I T ξ c => ∀ S X Z ev N Y J g (R : w682678 D g) 𝒮 Γ,
  v827334 (F := ℂ) S X Z T ξ ev N → 2 ≤ X → X ≤ Y → w310941 I ζ T ξ Y J R 𝒮 Γ → w864335 R c Y 𝒮
def w844289 : Prop := w280016 fun _ C ζ _ _ L _ _ I T ξ c => ∀ S X Z ev N m₀ l Y (Λ : w046264 C ζ m₀ l Y) (G : w892023 Λ L),
  v827334 (F := ℂ) S X Z T ξ ev N → 2 ≤ X → G.v364617 I ξ → (∀ j a, w357067 T (N ^ Y * G.U j a) ((X + Y) ^ c) (2 ^ (X + Y) ^ c)) ∧
    FiniteDimensional (v436134 T) (G.K T ξ) ∧ Module.finrank (v436134 T) (G.K T ξ) ≤ X * Y ^ 2
def w865545 : Prop := w280016 fun D C ζ _ _ L _ _ I T ξ _ => ∀ Y J g (R : w682678 D g) 𝒮 Γ m₀ l Y' (Λ : w046264 C ζ m₀ l Y'), w310941 I ζ T ξ Y J R 𝒮 Γ →
  ∀ p₀ ∈ 𝒮, AlgebraicIndependent ℚ p₀.1 → ∃ G : w892023 Λ L, G.v364617 I ξ ∧ w484119 I G T ξ R G.j p₀ ∧
    (∀ p ∈ 𝒮, ∃ φ : w377109 T →+* ℂ, w484119 I G T ξ R (val φ) p) ∧
    (∀ p ∈ 𝒮, p.1 = p₀.1 → ∃ σ : L ≃ₐ[v436134 T] L, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧ w484119 I G T ξ R (fun a => G.j (σ a)) p) ∧
    ∀ σ : L ≃ₐ[v436134 T] L, (∀ a, IsAlgebraic ℚ a → σ a = a) → ∃ p ∈ 𝒮, w484119 I G T ξ R (fun a => G.j (σ a)) p
def w120049 : Prop := w280016 fun D C ζ _ _ L _ _ I T ξ _ => ∀ x S X Z ev N Y J g (R : w682678 D g) 𝒮 Γ m₀ l Y' (Λ : w046264 C ζ m₀ l Y') (G : w892023 Λ L),
  w704127 I ζ x S X Z T ξ ev N → w310941 I ζ T ξ Y J R 𝒮 Γ → 2 ≤ Y' → G.v364617 I ξ → v405171 T (G.K T ξ) (T 0 * aeval T J)
def w226770 (R : w682678 D g) (β : ℂ → v996760 g (Fin m)) (κ : D.w499190 3) : Prop := ∃ b, C.θ 3 b I.c₀ ≠ 0 ∧
  w977758 D (fun u => R.pt false (β u).1) b ∧ w977758 D (fun u => R.pt true (β u).1) (v089970 κ.1 b)
def w719631 : Prop := w280016 fun D _ ζ _ _ _ _ _ I T ξ _ => ∀ X (Y : ℕ) J g (R : w682678 D g) 𝒮 Γ r y k β w443008 M, Is I X ξ →
  w310941 I ζ T ξ Y J R 𝒮 Γ → w482298 R (w965520 (v132272 J)) 𝒮 Γ Y r y k β w443008 M → ∀ i, w849500 r y (fun u => (β i u).2 I.z) ∧
    ((∃ s, 0 < s ∧ w383030 (fun u => (β i u).2 I.z) s) → (I.t → ∃ κ, w226770 I R (β i) κ) ∧ (¬ I.t → R.ρ false (M i) ≠ 1))
def w505611 : Prop := w280016 fun D C ζ _ _ _ _ _ I T ξ _ => ∀ Y J g (R : w682678 D g) 𝒮 (Γ : Subgroup (w467740 g)) r y β (e : ℕ) (M γ : Γ) κ u₀ O
  m₀ l Y' (Λ : w046264 C ζ m₀ l Y') v v', w310941 I ζ T ξ Y J R 𝒮 Γ → v782116 𝒮 r y β → v166931 r y u₀ O → l.Prime →
  (∀ u ∈ v017302, β (u + e) = w468274 M.1 (β u)) → IsNilpotent ((R.ρ false M).1.1 - 1) → (I.t → w226770 I R β κ) →
  let U := fun j => Λ.U I.c₀ (R.pt j (w468274 γ.1 (β u₀)).1)
  (I.t → ∃ g, v667774 Λ U O g) ∧ (v747052 Λ v v' (β u₀).2 U O I.t → lam R l v v' κ M γ I.t)
def w805224 : Prop := w797647 → w696546 → w837616 → w844289 → w865545 → w120049 → w719631 → w505611 → w810138.w527224.w964849 → w810138.w527224.w840114 → w810138.w527224.w547983 → w810138.w527224.w947552 →
  w810138.w527224.w837773 → v783488.w106873 → w249175
def w875239 : Prop := w810138.w250134.w197067 → w810138.w250134.w092639 → w810138.w250134.w907405 → w810138.w527224.w243048 → w810138.w527224.w642110 → w810138.w527224.w026662 → w810138.w527224.w895880 → w160960 → w844289 → w249175 → w447711
def w170503 (C : D.v410370) : Prop := ∀ σ y u U N v, C.w180751 σ y y u → w261936 D U y → D.v547096 U N v → ∀ M, 0 < M → w217210 M (u M * v) (v * u M)
def w199233 : Prop := F.w311857 → w573373 → w700457 → ∀ (S : w911996) D, w170503 (S.C D)
open Classical in
def w001338 : Prop := w608355 fun D C ζ => ∀ (m₀ n N e M : ℕ) (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (j : K →+* ℂ)
  (Ψ : Finset K) (t : Fin n → K) (b : Option (Fin (C.r 3)) → K) c₀, ∀ p ∈ D.X, w170503 C → 0 < N → 0 < e → 0 < M → C.θ 3 p c₀ ≠ 0 →
  IsTranscendenceBasis ℚ t → (∀ o, b o ∈ insert 0 Ψ ∧ j (b o) = M * o.elim ζ (v343061 (C.θ 3) c₀ p)) → ∃ c : ℕ,
  ∀ a m (I : v167553 C m) (s : K → Fin m) (s' : Fin n → Fin m) x (k : w870640) [NumberField k] (y : Fin m → k) U (N₀ P : ℕ) v
    (𝒬 : Finset ℕ) (w : ℕ → ValuationSubring k), w145762 Ψ N e a t → I.c₀ = c₀ → ¬ I.t → w588642 I ζ x (fun i => y i) → c ≤ P → y I.z ≠ 0 →
    w261936 D U (x false) → D.v547096 U N₀ v → (∀ f : MvPolynomial ↥(insert 0 Ψ) ℤ, aeval Subtype.val f = 0 → aeval (fun ψ => y (s ψ.1)) f = 0) →
    (∀ o, y (s (b o)) = M * y (o.elim I.ζ (I.u false))) → (∀ i, y (s (t i)) = y I.z ^ a (t i) * y (s' i)) →
    (∀ p ∈ 𝒬, p.Prime ∧ (w p).valuation (p : k) < 1 ∧ (∀ i, y i ∈ w p) ∧
      (∀ ψ ∈ Ψ, a ψ < P ∧ (w p).valuation (y (s ψ)) = (w p).valuation (y I.z) ^ a ψ) ∧ ∃ (π : k) (i : ℕ), 0 < i ∧ i ≤ P ∧
        (w p).valuation π < 1 ∧ (∀ z, (w p).valuation z < 1 → (w p).valuation z ≤ (w p).valuation π) ∧
        (w p).valuation (y I.z) = (w p).valuation π ^ i) → w806987 I ζ m₀ c P x y v 𝒬 w
def w249148 : Prop := w334258 → w273445 → w021657 → w160960 → w193571 → w952300 → N.w632331 → w001338
def w236753 (t : Bool) : Prop := w608355 fun D C ζ => ∀ m₀, w170503 C → ∃ m c : ℕ, ∀ y (k : w870640) (η : ℝ) U (N P : ℕ) v (𝒬 : Finset ℕ), C.w231743 k y →
  C.v489348 k y η → w261936 D U y → D.v547096 U N v → 2 ≤ P → Module.finrank ℚ k ≤ P →
  (∀ p ∈ 𝒬, p.Prime ∧ ∃ O : ValuationSubring ℂ, O.valuation (p : ℂ) < 1 ∧ (w839332 C y O ↔ ¬ t) ∧ (t → ∃ σ, w521768 O σ ∧ ∃ a ∈ k, σ a ≠ a ∧ v893965 C k y)) →
  ∃ ℱ : Finset (Finset ℕ), ℱ.card ≤ P ^ c ∧ ∑ p ∈ 𝒬 \ ℱ.sup id, Real.log p ≤ η / P + P ^ c ∧ ∀ w529624 ∈ ℱ,
    ∃ (I : v167553 C m) (x : _) (k' : w870640) (_ : NumberField k') (y' : Fin m → k') (w : _), x false = y ∧ w588642 I ζ x (fun i => y' i) ∧
      y' I.z ≠ 0 ∧ Module.finrank ℚ k' ≤ P ^ c ∧ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y') ≤ P ^ c * (η + 1) ∧
      ∀ P', P ^ c ≤ P' → Is I P' y' ∧ w806987 I ζ m₀ c P' x y' v w529624 w
def w052258 : Prop := w334258 → w021657 → w810138.w527224.w102575 → w810138.w527224.w064731 → w236753 true
def w846295 : Prop := w273120 → w666396 → w550691 → w001338 → w810138.w527224.w710439 → w810138.w527224.w064731 → w236753 false
def w209561 : Prop := F.w311857 → w810138.w527224.w248785 → w447711 → w236753 true → w236753 false → ∀ S : w911996, (∀ D, w170503 (S.C D)) → w084010 S → v116446 S → w460792 S
end w581521.H
