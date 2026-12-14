import P.M17741
set_option autoImplicit false
noncomputable section
namespace w810138.w527224
open Matrix Complex Filter Topology
open w810138.w468798 (w541248 sym w052118 v996760 w925139 v017302 w468274 w177209)
open w810138.w250134 (w455416 w377109 v436134 val w059768 v827334 v405171 v795985 w357067 w418758)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def w721935 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) (K : Subfield ℂ), Countable K →
  (∀ σ : ℂ ≃+* ℂ, (∀ y ∈ K, σ y = y) → ∀ p ∈ X, ∃ p', F.v089376 X θ σ p p') → F.w174506 θ K X
def w666396 : Prop := ∀ g M, v080436 g M → ∀ c₀ : w529675 g M, ∃ 𝓔 : Finset (MvPolynomial (Option (w529675 g M)) ℤ),
  (∀ τ ∈ w499241 g, w814753 M τ c₀ ≠ 0 → ∀ f ∈ 𝓔,
    MvPolynomial.aeval (fun o : Option (w529675 g M) => o.elim (ex (1 / (8 * M ^ 2))) (v455516 M c₀ τ)) f = 0) ∧
  ∀ x : w529675 g M → ℂ, (∀ f ∈ 𝓔, MvPolynomial.aeval (fun o : Option (w529675 g M) => o.elim (ex (1 / (8 * M ^ 2))) x) f = 0) →
    (∃ T, w590911 T ∧ ∀ c ∈ T, x c ≠ 0) → ∃ τ ∈ w499241 g, w814753 M τ c₀ ≠ 0 ∧ v455516 M c₀ τ = x
def w243048 : Prop := ∀ m : ℕ, ∃ c : ℕ, ∀ (σ : Type) [Fintype σ] (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (S : Fin m → ℂ) (X Y Z : ℕ) (T : σ → L) ξ ev N,
  v827334 S X Z T ξ ev N → 2 ≤ Y → X ≤ Y → Y ^ c ≤ Z → ∀ f : MvPolynomial (Fin m) ℤ, w418758 f Y (2 ^ Y) →
    MvPolynomial.aeval S f = 0 → MvPolynomial.aeval ξ f = 0
def w315647 : Prop := ∀ g M m : ℕ, ∃ c : ℕ, ∀ (σ : Type) [Fintype σ] (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (S : Fin m → ℂ) (X Z : ℕ) (T : σ → L) ξ ev N
  (I : v167553 g M m) t, v827334 S X Z T ξ ev N → 2 ≤ X → X ^ c ≤ Z → Is I X S t → Is I X ξ t
def w588512 : Prop := ∀ n q : ℕ, ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin (n + 1) → L), IsTranscendenceBasis ℚ T →
  ∀ (κ : Type) [Fintype κ] (b : κ → L) (N : κ → ℕ) (e : κ → ℕ) (Y : ℕ), Fintype.card κ ≤ q → 2 ≤ Y →
  (∀ k, 0 < N k ∧ w357067 T (N k * T 0 ^ e k * b k) Y (2 ^ Y) ∧ w250134.v957260 T (b k) ≤ Y) →
  ∃ (J : MvPolynomial (Fin (n + 1)) ℤ) (a : ℕ) (Q : w468798.w273579 (Option (Fin n)) κ), ¬ MvPolynomial.X 0 ∣ J ∧
    w418758 J (Y ^ c) (2 ^ Y ^ c) ∧ Q.h = w965520 (v132272 J) ^ (a + 1) ∧ (∀ k, (Q.P k).natDegree ≤ Y) ∧
    (∀ (φ : w377109 T →+* ℂ) k (y : ℂ), N k * val φ (T 0) ^ e k * y = val φ (N k * T 0 ^ e k * b k) →
      w468798.w634623 (Q.P k) (w364621 fun i => val φ (T i)) y = 0) ∧
    ∀ (σ : L ≃ₐ[v436134 T] L) k, σ (b k) ≠ b k → ∃ x ∈ w377109 T, ∃ i : ℕ, (σ (b k) - b k) * x = (T 0 * w059768 T J) ^ i
def w971083 : Prop := ∀ (σ κ : Type) [Fintype σ] [Fintype κ] (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L), IsTranscendenceBasis ℚ T →
  ∀ (ξ : κ → L) (φ₀ : w377109 T →+* ℂ), (∀ k, ξ k ∈ w377109 T) → ∀ W ∈ 𝓝 fun k => val φ₀ (ξ k),
    ∀ᶠ w in 𝓝 fun i => val φ₀ (T i), ∃ φ : w377109 T →+* ℂ, (∀ i, val φ (T i) = w i) ∧ (fun k => val φ (ξ k)) ∈ W
def w696546 : Prop := ∀ g M m n, v080436 g M → ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : v167553 g M m) c₀ t τ τ' S X Z
  (T : Fin (n + 1) → L) ξ ev N, w704127 I c₀ t τ τ' S X Z T ξ ev N → X ^ c ≤ Z → ∃ J 𝒮 Γ ρ,
    w310941 I c₀ T ξ (X ^ c) J 𝒮 Γ ρ ∧ ∃ p ∈ 𝒮, p.1 = w364621 (fun i => val ev (T i)) ∧ v379739 p.2 = τ ∧ v405800 p.2 = τ' ∧ p.2.2 = S
def w837616 : Prop := ∀ g M m n, v080436 g M → ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : v167553 g M m) c₀ S X Z (T : Fin (n + 1) → L) ξ ev N Y J 𝒮 Γ ρ,
  v827334 (F := ℂ) S X Z T ξ ev N → 2 ≤ X → X ≤ Y → w310941 I c₀ T ξ Y J 𝒮 Γ ρ → w864335 c Y 𝒮
def w805687 : Prop := ∀ g M m n, 16 ∣ M → 0 < M → ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : v167553 g M m) c₀ S X Z (T : Fin (n + 1) → L) ξ ev N
  (l : ℕ) (G : v893965 g L), v827334 (F := ℂ) S X Z T ξ ev N → 2 ≤ X → Odd l → G.v364617 I c₀ l ξ →
  (∀ k, G.ζ k ∈ w455416 T) ∧ (∀ a, 2 ^ g * N * G.U a ∈ w455416 T ∧ 2 ^ g * N * G.U' a ∈ w455416 T) ∧
  ∃ (κ : Type) (_ : Fintype κ) (x : κ → L), Fintype.card κ ≤ (X + l) ^ c ∧
    G.K T ξ = IntermediateField.adjoin (v436134 T) (Set.range x) ∧ ∀ i, w357067 T (x i) (X ^ c) (2 ^ X ^ c)
def w484119 {g M m n : ℕ} {L : Type} [Field L] [CharZero L] (G : v893965 g L) (c₀ : w529675 g M) (l : ℕ) (T : Fin (n + 1) → L)
    (ξ : Fin m → L) (φ : L → ℂ) (p : w355979 g n m) : Prop :=
  p.1 = w364621 (fun i => φ (T i)) ∧ (∀ i, p.2.2 i = φ (ξ i)) ∧ G.w186797 c₀ l φ (v379739 p.2) (v405800 p.2)
def w865545 : Prop := ∀ g M m n, v080436 g M → ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : v167553 g M m) c₀ (T : Fin (n + 1) → L) ξ Y J 𝒮 Γ ρ (l : ℕ),
  IsTranscendenceBasis ℚ T → (∀ i, ξ i ∈ w377109 T) → w310941 I c₀ T ξ Y J 𝒮 Γ ρ → Odd l → ∀ p₀ ∈ 𝒮, AlgebraicIndependent ℚ p₀.1 →
  ∃ G : v893965 g L, G.v364617 I c₀ l ξ ∧ w484119 G c₀ l T ξ G.j p₀ ∧ (∀ p ∈ 𝒮, ∃ φ : w377109 T →+* ℂ, w484119 G c₀ l T ξ (val φ) p ∧
      ∀ a, IsAlgebraic ℚ a → val φ a = G.j a) ∧
    ∀ p ∈ 𝒮, p.1 = p₀.1 → ∃ σ : L ≃ₐ[v436134 T] L, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧
      w484119 G c₀ l T ξ (fun a => G.j (σ a)) p
def w296086 : Prop := ∀ g M m n, v080436 g M → ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : v167553 g M m) c₀ (T : Fin (n + 1) → L) ξ Y J 𝒮 Γ ρ (l : ℕ) (G : v893965 g L),
  IsTranscendenceBasis ℚ T → (∀ i, ξ i ∈ w377109 T) → (∀ a, G.U a ∈ w377109 T ∧ G.U' a ∈ w377109 T) → w310941 I c₀ T ξ Y J 𝒮 Γ ρ →
  0 < l → G.v364617 I c₀ l ξ → (∀ p ∈ 𝒮, ∃ φ : w377109 T →+* ℂ, w484119 G c₀ l T ξ (val φ) p ∧
      ∀ a, IsAlgebraic ℚ a → val φ a = G.j a) →
  ∀ σ : L ≃ₐ[v436134 T] L, (∀ a, IsAlgebraic ℚ a → σ a = a) → ∃ p ∈ 𝒮, w484119 G c₀ l T ξ (fun a => G.j (σ a)) p
open Classical in
def w964849 : Prop := ∀ (n : ℕ) (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin (n + 1) → L), IsTranscendenceBasis ℚ T →
  ∀ (E : IntermediateField (v436134 T) L) [FiniteDimensional (v436134 T) E] (O : ValuationSubring L) (I₀ : Finset (E →ₐ[v436134 T] L)),
  w250134.Over (w059768 T) (MvPolynomial.X 0) O →
  (∀ ι, ι ∈ I₀ ↔ ∃ σ : L ≃ₐ[v436134 T] L, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧ ι = v163401 E σ) →
  (∀ ι : E →ₐ[v436134 T] L, ∃ ι₀ ∈ I₀, ∀ a, ι a ∈ O ↔ ι₀ a ∈ O) ∧
  ∀ B, v795985 O B → B.card * I₀.card = (B ∩ I₀).card * Module.finrank (v436134 T) E
def w849500 {d : Type} (r : ℝ) (y : d → ℂ) (f : ℂ → ℂ) : Prop := AnalyticOnNhd ℂ f v017302 ∧
  ∃ P : Polynomial (MvPolynomial (Option d) ℚ), P.Monic ∧ ∀ u ∈ v017302,
    P.eval₂ (MvPolynomial.aeval (w617739 r y u) : MvPolynomial (Option d) ℚ →ₐ[ℚ] ℂ).toRingHom (f u) = 0
def w383030 (f : ℂ → ℂ) (ρ : ℚ) : Prop := ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun u => f u / ex (ρ * u)) (comap im atTop) (𝓝 c)
def w840114 : Prop := ∀ (d : Type) [Fintype d] (r : ℝ) (y : d → ℂ) (f : ℂ → ℂ), w849500 r y f → (∃ u ∈ v017302, f u ≠ 0) →
  ∃ ρ : ℚ, 0 ≤ ρ ∧ w383030 f ρ
def w547983 : Prop := ∀ (n : ℕ) (r : ℝ) (y : Fin n → ℂ), 0 < r → AlgebraicIndependent ℚ y → ∃ u₀,
  AlgebraicIndependent ℚ (w617739 r y u₀) ∧ ∃ O : ValuationSubring ℂ,
    w250134.Over (w059768 fun i => w617739 r y u₀ (finSuccEquiv n i)) (MvPolynomial.X 0) O ∧ u₀ ∈ v017302 ∧
    (∀ f, w849500 r y f → f u₀ = 0 → ∀ u ∈ v017302, f u = 0) ∧ ∀ f f' ρ ρ', w849500 r y f → w849500 r y f' → w383030 f ρ → w383030 f' ρ' →
      (O.valuation (f u₀) ≤ O.valuation (f' u₀) ↔ ρ' ≤ ρ)
def w334258 : Prop := ∀ g M, v080436 g M → ∀ (σ : ℂ ≃+* ℂ) (c₀ : w529675 g M), ∀ τ ∈ w499241 g, ∀ τ' ∈ w499241 g, w814753 M τ c₀ ≠ 0 →
  σ (ex (1 / (8 * M ^ 2))) = ex (1 / (8 * M ^ 2)) → (∀ c, σ (v455516 M c₀ τ c) = v455516 M c₀ τ' c) →
  ∃ u, w180751 σ τ τ' u ∧ w217070 (2 * M) (u (2 * M)) 1 ∧ ∃ k : ℕ, ∀ l N : ℕ, 0 < N → 32 * l ^ 2 ∣ N → ∀ a,
    σ (v482476 l c₀ τ a) = ex (1 / (8 * M ^ 2)) ^ k * v482476 l c₀ τ' (u N *ᵥ a)
def w969794 : Prop := ∀ g M m n, v080436 g M → ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : v167553 g M m) c₀ S X Z (T : Fin (n + 1) → L) ξ ev N
  (l : ℕ) (G : v893965 g L), v827334 (F := ℂ) S X Z T ξ ev N → 2 ≤ X → 0 < l → G.v364617 I c₀ l ξ →
  FiniteDimensional (v436134 T) (G.K T ξ) ∧ Module.finrank (v436134 T) (G.K T ξ) ≤ (X + l) ^ c
def w120049 : Prop := ∀ g M m n, v080436 g M → ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : v167553 g M m) c₀ t τ τ' S X Z (T : Fin (n + 1) → L) ξ ev N
  Y J 𝒮 Γ ρ (l : ℕ) (G : v893965 g L), w704127 I c₀ t τ τ' S X Z T ξ ev N → w310941 I c₀ T ξ Y J 𝒮 Γ ρ → l.Prime → Odd l →
  G.v364617 I c₀ l ξ → v405171 T (G.K T ξ) (T 0 * MvPolynomial.aeval T J)
def w630782 : Prop := ∀ g M m n, v080436 g M → ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : v167553 g M m) c₀ (T : Fin (n + 1) → L) ξ Y J 𝒮 Γ ρ r y β,
  IsTranscendenceBasis ℚ T → (∀ i, ξ i ∈ w377109 T) → w310941 I c₀ T ξ Y J 𝒮 Γ ρ → v782116 𝒮 r y β →
  (∀ i, w849500 r y fun u => (β u).2 i) ∧ ∀ l : ℕ, 0 < l → ∀ a,
    w849500 r y (fun u => v482476 l c₀ (v379739 (β u)) a) ∧ w849500 r y fun u => v482476 l c₀ (v405800 (β u)) a
def w719631 : Prop := ∀ g M m n, v080436 g M → ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : v167553 g M m) c₀ t τ τ' S X Z (T : Fin (n + 1) → L) ξ ev N
  (Y : ℕ) J 𝒮 Γ ρ r y k β w443008 R, w704127 I c₀ t τ τ' S X Z T ξ ev N → w310941 I c₀ T ξ Y J 𝒮 Γ ρ →
  w482298 (w965520 (v132272 J)) 𝒮 Γ ρ Y r y k β w443008 R → ∀ i, (∃ s, 0 < s ∧ w383030 (fun u => (β i u).2 I.z) s) →
  (t.isLeft → ∃ κ ∈ w006465 g M, w217070 32 κ.1 1 ∧ ∃ b, w814753 M (sym b) c₀ ≠ 0 ∧ w977758 (fun u => w701003 false (β i u).1) b ∧
    w977758 (fun u => w701003 true (β i u).1) (w177209 κ b)) ∧ (t.isRight → ρ false (R i) ≠ 1)
def w947552 : Prop := ∀ (G Ω : Type) [Group G] [Finite Ω] (π : G → Ω) (lam : G → Prop) (B : Set Ω) (K c : ℕ)
  (H : Subgroup G) [H.Normal] [H.FiniteIndex], (∀ a b x, π a = π b → π (x * a) = π (x * b)) →
  (∀ a, ∀ h ∈ H, π (h * a) = π a) → (∀ a, π a ∈ B → lam a) → w046834 K c lam →
  (B ∩ Set.range π).ncard * K ≤ c * (Set.range π).ncard
def w753270 : Prop := ∀ g M, v080436 g M → ∀ (c₀ : w529675 g M) (τ : ℂ → w300491 g) (z : ℂ → ℂ) (R : w467740 g) (e l : ℕ) (s₀ : ℚ) (N : v460876 g ℤ)
  (s : ℤ), l.Prime → M < l → 0 < e → R ∈ w006465 g M → w217070 4 R.1 1 → (R.1 - 1) * (R.1 - 1) = 0 → w238469 (R.1 - 1) →
  (∀ u ∈ v017302, τ u ∈ w499241 g ∧ w814753 M (τ u) c₀ ≠ 0 ∧ τ (u + e) = v089970 R.1 (τ u) ∧ z (u + e) = z u) →
  w383030 z s₀ → w385141 l (Nᵀ * J (Fin g) ℤ + J (Fin g) ℤ * N) →
  (∀ a, ∃ (η : v574918 g) (D k : ℕ) (q : ℚ), 0 < D ∧ w383030 (fun u => v482476 l c₀ (τ u) ((4 : ℤ) • a + (2 * l : ℤ) • η)) q ∧
    D * q = k * s₀ ∧ w993658 l N s a D k) → ∃ b : ℤ, w385141 l (s • (R.1 - 1) - b • N)
def w193751 : Prop := ∀ g (y : w613553 g → ℚ), AnalyticOnNhd ℂ (fun v : w541248 g => w456816 (sym v) y) (w468798.w624951 g)
def w550012 : Prop := ∀ g M, v080436 g M → ∀ (c₀ : w529675 g M) (γ : w467740 g), γ ∈ w006465 g M → w217070 4 γ.1 1 → w217070 (2 * M) γ.1 1 ∧
  ∃ k : ℕ, ∀ τ ∈ w499241 g, w814753 M τ c₀ ≠ 0 → w814753 M (v089970 γ.1 τ) c₀ ≠ 0 ∧ v455516 M c₀ (v089970 γ.1 τ) = v455516 M c₀ τ ∧
    ∀ l : ℕ, 0 < l → (∀ a, v482476 l c₀ τ a = ex (1 / (8 * M ^ 2)) ^ k * v482476 l c₀ (v089970 γ.1 τ) (γ.1 *ᵥ a)) ∧
      (w217070 (32 * l ^ 2 * M ^ 2) γ.1 1 → v482476 l c₀ (v089970 γ.1 τ) = v482476 l c₀ τ)
def w435401 : Prop := ∀ g M (E F : Type) [Field E] [Field F] (ι : E →+* F) (O : ValuationSubring F) l v v' (ω z : E)
  (U U' : v574918 g → E) (t : w568236 g M), ((O.comap ι).valuation z < 1 ↔ O.valuation (ι z) < 1) ∧
  (w870515 ω U U' (O.comap ι) ↔ w870515 (ι ω) (ι ∘ U) (ι ∘ U') O) ∧
  (v747052 l v v' ω z U U' (O.comap ι) t ↔ v747052 l v v' (ι ω) (ι z) (ι ∘ U) (ι ∘ U') O t)
def v166931 {n : ℕ} (r : ℝ) (y : Fin n → ℂ) (u₀ : ℂ) (O : ValuationSubring ℂ) : Prop := u₀ ∈ v017302 ∧
  (∀ f, w849500 r y f → f u₀ = 0 → ∀ u ∈ v017302, f u = 0) ∧ ∀ f f' ρ ρ', w849500 r y f → w849500 r y f' → w383030 f ρ → w383030 f' ρ' →
    (O.valuation (f u₀) ≤ O.valuation (f' u₀) ↔ ρ' ≤ ρ)
def lam {g M : ℕ} {Γ : Type} [Group Γ] (ρ : Bool → Γ →* w467740 g) (l : ℕ) (v v' : w662671 g ℤ) (κ : w467740 g) (R : Γ) (γ : Γ) :
    w568236 g M → Prop
  | .inl _ => w385141 l (w416691 (ρ true γ * κ * (ρ false γ)⁻¹) * v - v' * w416691 (ρ true γ * κ * (ρ false γ)⁻¹))
  | .inr _ => w385141 l (w411305 ((ρ false (γ * R * γ⁻¹)).1 - 1) * v - v * w411305 ((ρ false (γ * R * γ⁻¹)).1 - 1))
def w505611 : Prop := ∀ g M m n, v080436 g M → ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : v167553 g M m) c₀ t X (T : Fin (n + 1) → L) ξ
  (Y : ℕ) J 𝒮 (Γ : Subgroup (w467740 (g + g))) ρ r y β (e l : ℕ) (R γ : Γ) (κ : w467740 g) u₀ O v v', IsTranscendenceBasis ℚ T →
  (∀ i, ξ i ∈ w377109 T) → Is I X ξ t → ξ I.z ≠ 0 → w310941 I c₀ T ξ Y J 𝒮 Γ ρ → v782116 𝒮 r y β → v166931 r y u₀ O →
  (β u₀).2 I.z ≠ 0 → l.Prime → M < l → 0 < e → (∀ u ∈ v017302, β (u + e) = w468274 R.1 (β u)) →
  ((ρ false R).1 - 1) * ((ρ false R).1 - 1) = 0 → w238469 ((ρ false R).1 - 1) →
  (t.isLeft → κ ∈ w006465 g M ∧ w217070 32 κ.1 1 ∧ ∃ b, w814753 M (sym b) c₀ ≠ 0 ∧ w977758 (fun u => w701003 false (β u).1) b ∧
    w977758 (fun u => w701003 true (β u).1) (w177209 κ b)) →
  (t.isLeft → w870515 ((β u₀).2 I.ζ) (v482476 l c₀ (v379739 (w468274 γ.1 (β u₀)))) (v482476 l c₀ (v405800 (w468274 γ.1 (β u₀)))) O) ∧
  (v747052 l v v' ((β u₀).2 I.ζ) ((β u₀).2 I.z) (v482476 l c₀ (v379739 (w468274 γ.1 (β u₀)))) (v482476 l c₀ (v405800 (w468274 γ.1 (β u₀)))) O t →
    lam ρ l v v' κ R γ t)
def w837773 : Prop := ∀ (Ω : Type) [Finite Ω] (k K c : ℕ) (A : Fin k → Set Ω) (B : Set Ω),
  (∀ i i', A i = A i' ∨ Disjoint (A i) (A i')) → (∀ i, (B ∩ A i).ncard * K ≤ c * (A i).ncard) →
  (B ∩ ⋃ i, A i).ncard * K ≤ c * (⋃ i, A i).ncard
end w810138.w527224
