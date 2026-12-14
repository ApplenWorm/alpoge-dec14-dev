import P.M01368

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module w341306 w341306.w618655
open Filter hiding map

namespace w675311.E

structure w704127 where
  (s N n d a b e T : ℕ)
  G : Fin (s + 1) → v288669 N ℂ
  y : Fin T → ℂ
  g : Matrix (Fin N) (Fin N) ℂ

def w704127.le (D : w704127) (σ : ℕ) : Prop := D.s + D.N + D.n + D.d + D.a + D.b + D.e + D.T ≤ σ ∧ ∀ j, (D.G j).totalDegree ≤ σ

def v875870 (P : w704127 → ℕ → ℕ → Prop) : Prop := ∀ D, ∃ k, ∀ E, P D k E

def w429736 (P : w704127 → ℕ → ℕ → Prop) : Prop := ∀ E : ℕ → ℕ → ℕ, Computable₂ E →
  w686899 fun σ c => ∀ D : w704127, D.le σ → ∃ k ≤ c, P D k (E σ k)

def w704127.w207321 (D : w704127) (k : ℕ) : Prop := ∀ e ≤ k, v090508 D.n D.d D.a D.b e D.G

def w155721 (D : w704127) (k w998653 : ℕ) : Prop := D.g.det ≠ 0 → (∀ Y, w393319 Y (w258717 D.G) = 0 → Y = 0) →
  (∀ α, (w258717 D.G).coeff α ∈ w536605 D.y) → (∀ α, (w547636 D.g (w258717 D.G)).coeff α ∈ w536605 D.y) → ∀ i j, w851393 k D.y (D.g i j)

def w864013 (D : w704127) (k w998653 : ℕ) : Prop := D.w207321 k → (∀ j, w231743 (w536605 D.y) D.d (D.G j)) → w466844 D.n D.a D.b k D.G D.y

def w093909 (D : w704127) (k E : ℕ) : Prop := 0 < D.a ∧ D.b = 0 → D.w207321 k →
  w837877 (w536605 D.y) (D.N - (D.n + 1)) D.e (w258717 D.G) →
    ∃ p ≤ k, ∃ τ : Fin p → ℂ, w138718 E k D.y τ ∧ w492574 k (w258717 D.G) D.y τ

def w726573 (D : w704127) (k E : ℕ) : Prop := 0 < D.a ∧ 0 < D.b → D.w207321 k →
  w837877 (w536605 D.y) (D.N - (D.n + 1)) D.e (w258717 D.G) →
    ∃ p ≤ k, ∃ τ : Fin p → ℂ, w073324 E k D.y τ ∧ w492574 k (w258717 D.G) D.y τ

def w552825 : Prop := ∀ f : ℕ → ℕ, Computable f → ∃ g : ℕ → ℕ, Computable g ∧ Monotone g ∧ f ≤ g

def w687482 : Prop := ∀ (ι K : Type) [Fintype ι] [Field K] [CharZero K] (p m : ℕ) (y : ι → K) (τ : Fin p → K)
  (π : (Fin m → Fin p) → K), IntermediateField.adjoin ℚ (Set.range y) = ⊤ → AlgebraicIndependent ℚ τ → π ≠ 0 →
  (∀ O : ValuationSubring K, Over ℚ O → w410675 ℚ O {z | (∀ i, y i ∈ O) → O.valuation z = 1} τ π) →
    ∀ᶠ k in atTop, ∀ E, w073324 E k y τ

def w140877 : Prop := ∀ (ι K L : Type) [Fintype ι] [Field K] [Field L] (φ : K →+* L) (E k p : ℕ) (y : ι → K)
  (τ' : Fin p → L), w073324 E k (φ ∘ y) τ' ↔ ∃ τ, τ' = φ ∘ τ ∧ w073324 E k y τ

def w818824 : Prop := w686899 fun σ c => 0 < c ∧ ∀ (k T p q h m : ℕ) (K : Type) [Field K] [CharZero K]
  (y : Fin T → K) (τ : Fin p → K) (z : Fin q → K) (t : Fin h → Fin q → Fin p → K) (π : (Fin m → Fin p) → K)
  (w : AbsoluteValue K ℝ) (v : Fin m → Fin p → K) (w553964 : Fin m → Fin q → K) (o : Option (Fin p)), k + q + h + m ≤ σ →
  (∀ l, z l ≠ 0) → (∀ j i a, v i a = ∑ l, t j l a * w553964 i l) →
  (w310941 k (fun _ : Unit => (0 : K)) (fun j (u : Option (Fin p) × (Fin m → Fin q)) =>
      w439204 (u.1.elim 1 τ * w668941 π (t j ∘ u.2))) (fun _ _ => 0) → ∀ Λ : ℝ, 1 ≤ Λ → (∀ i l, w (w553964 i l) ≤ Λ) →
    ((∀ N : ℕ, 0 < N → 1 ≤ w N) → w (o.elim 1 τ * w668941 π v) ≤ c * Λ ^ m) ∧
      (IsNonarchimedean w → w (c * (o.elim 1 τ * w668941 π v)) ≤ Λ ^ m)) ∧
  (w310941 k y (fun j => Sum.elim (fun u : Option (Fin p) × (Fin m → Fin q) => w439204 (u.1.elim 1 τ * w668941 π (t j ∘ u.2)))
      fun l : Fin q ⊕ Fin q => w407273 (t j (l.elim id id)) (l.elim z fun l => (z l)⁻¹)) (fun _ _ => 0) →
    IsNonarchimedean w → w c = 1 → (∀ i, w (y i) ≤ 1) → (∀ i l, w (z l) = 1 → w (w553964 i l) ≤ 1) →
      w (o.elim 1 τ * w668941 π v) ≤ 1)

def w356908 : Prop := w686899 fun σ c => ∀ (k T : ℕ) (K : Type) [Field K] [NumberField K] (y : Fin T → K) (x : K), k + T ≤ σ →
  w787591 k y x → Height.logHeight₁ x ≤ c * (finrank ℚ K + ∑ i, Height.logHeight₁ (y i))

def w593330 : Prop := ∃ E : ℕ → ℕ, Computable E ∧ w686899 fun σ c => ∀ (k T p M : ℕ) (K : Type) [Field K] [NumberField K]
  (y : Fin T → K) (τ : Fin p → K), k + T + finrank ℚ K ≤ σ → 0 < M → w073324 (E σ) k y τ →
  (∀ O : ValuationSubring K, O.valuation (M : K) = 1 → ∀ i, y i ∈ O) → ∀ a, Height.logHeight₁ (τ a) ≤
    c * (1 + Real.log M + Real.log |(discr K : ℝ)|) + (∑ i, Height.logHeight₁ (y i)) / (σ + 1)

def w662380 (Q : ∀ (_σ _c s N _n _d _a _b : ℕ) (K : Type) [Field K] [NumberField K] (_ : w572068 s N K), Prop) : Prop :=
  w686899 fun σ c => ∀ (s N n d a b : ℕ) (K : Type) [Field K] [NumberField K] (F : w572068 s N K), s + N + n + d + a + b ≤ σ →
    0 < a → w371974 n d a b F → Q σ c s N n d a b K F

def w932892 {K : Type} [Field K] (M : ℕ) (P : ValuationSubring K → Prop) : Prop := ∀ O : ValuationSubring K,
  O.valuation (M : K) = 1 → P O

def w424664 : Prop := ∃ c, ∀ (K : Type) [Field K] [NumberField K] (D : ℕ), 0 < D →
  (∀ I : Ideal (𝓞 K), (D : 𝓞 K) ∈ I → ∃ (x : 𝓞 K) (t : ℕ), x ∈ I ∧ 0 < t ∧ (t : ℝ) ≤ w236842 c (finrank ℚ K) |(discr K : ℝ)| ∧
    v489348 (D * w236842 c (finrank ℚ K) |(discr K : ℝ)|) (x : K) ∧ ∀ y ∈ I, x ∣ t * y) ∧
  ∀ y : 𝓞 K, ∃ z : 𝓞 K, v489348 (D * w236842 c (finrank ℚ K) |(discr K : ℝ)|) ((y - D * z : 𝓞 K) : K)

def w866278 : Prop := w686899 fun σ c => ∀ (μ ν K : Type) [Fintype μ] [DecidableEq μ] [Fintype ν] [Field K] [NumberField K]
  (A : Matrix μ ν K) (M : ℕ) (H : ℝ), Fintype.card μ + Fintype.card ν ≤ σ → 0 < M → 1 ≤ H → (∀ i j, v074912 H (A i j)) →
  (w932892 M fun O => (∀ i j, A i j ∈ O) ∧ ∃ I : μ → ν, O.valuation (A.submatrix id I).det = 1) → ∃ B : Matrix ν μ K,
    A * B = 1 ∧ ∀ i j, v074912 (w236842 c (finrank ℚ K) (H * |(discr K : ℝ)|)) (B i j) ∧ w932892 M fun O => B i j ∈ O

def w566519 : Prop := ∀ (s N d : ℕ) (k : Type) [Field k] (F : w572068 s N k), (d.factorial : k) ≠ 0 → w294144 d F →
  ((∀ z : v973332 s N → Fin (d + 1), eval (fun q => ((z q : ℕ) : k)) F = 0) → F = 0) ∧ ∀ β, w553143 d F β ∈
    Submodule.span k (Set.range fun z : v973332 s N → Fin (d + 1) => w238639 F fun q => ((z q : ℕ) : k))

def w063965 : Prop := w662380 fun _ c _ N n d _ _ K _ _ F => ∀ (M : ℕ) (H : ℝ), 0 < M → 1 ≤ H → (∀ α, v074912 H (F.coeff α)) →
  (w932892 M fun O => w966096 (N - (n + 1)) d O F) → ∃ e ≤ c, ∃ y : Fin c → K, w837877 (w536605 y) (N - (n + 1)) e F ∧
    ∀ i, v074912 (w236842 c (finrank ℚ K) (H * |(discr K : ℝ)|)) (y i) ∧ w932892 (M * d.factorial) fun O => y i ∈ O

def w123246 : Prop := w662380 fun σ c _ _ _ _ _ _ K _ _ F => ∀ (k T p : ℕ) (φ : K →+* ℂ) (y : Fin T → K) (τ : Fin p → K)
  (H : ℝ), k ≤ σ → p ≤ σ → 1 ≤ H → w492574 k (map φ F) (φ ∘ y) (φ ∘ τ) → (∀ i, v074912 H (τ i)) →
    w216535 (c * finrank ℚ K) (w236842 c (finrank ℚ K) H) F

def w229169 : Prop := w662380 fun _ c _ N n d _ b K _ _ F => b = 0 → ∀ M : ℕ, 0 < M →
  (w932892 M fun O => w966096 (N - (n + 1)) d O F) → w216535 (c * finrank ℚ K) (w236842 c (finrank ℚ K) (M * |(discr K : ℝ)|)) F

def w759848 : Prop := ∀ J : ℕ → ℕ, Computable J → w662380 fun σ c _ N n d _ b K _ _ F => 0 < b → finrank ℚ K ≤ σ →
  ∀ (M : ℕ) (H : ℝ), 0 < M → 1 ≤ H → (w932892 M fun O => w966096 (N - (n + 1)) d O F) → (∀ α, v074912 H (F.coeff α)) →
    ∃ c₀ ≤ c, σ ≤ c₀ ∧ ∀ H' : ℝ, 1 ≤ H' → H ≤ H' ^ J c₀ →
      w216535 (c₀ * finrank ℚ K) (w236842 c (finrank ℚ K) (M * |(discr K : ℝ)|) * H') F

def w963990 : Prop := w686899 fun σ c => 0 < c ∧ ∀ (s N n d a b : ℕ) (k : Type) [Field k] (F : w572068 s N k), s + N + d ≤ σ →
  (c : k) ≠ 0 → 0 < a → 0 < d → w294144 d F → F ≠ 0 → w887255 n d a b (w001567 d F) → ∃ I, (w141780 I F).det ≠ 0

def w639657 : Prop := w662380 fun _ c _ N n d a b _ _ _ F => 0 < c ∧ w932892 c fun O => w279385 n d a b O F →
  w966096 (N - (n + 1)) d O F

def w724677 : Prop := w662380 fun _ c _ N _ _ _ _ K _ _ F => ∀ (g : GL (Fin N) K) (H : ℝ), 1 ≤ H →
  (∀ α, v074912 H (F.coeff α) ∧ v074912 H ((w547636 g.val F).coeff α)) → ∀ i j, v074912 (w236842 c (finrank ℚ K) H) (g.val i j)

def w432403 : Prop := w662380 fun _ c s N n d a b K _ _ F => ∀ (φ : K →+* ℂ) (H : ℝ), 1 ≤ H → (∀ α, v489348 H (F.coeff α)) →
  ∃ (D k e' : ℕ) (G : Fin (s + 1) → v288669 N (𝓞 K)) (γ : w915440 N n a ℂ) (Z : Set ℂ), 0 < D ∧ (D : ℝ) ≤ w236842 c (finrank ℚ K) H ∧
    n + 1 ≤ N ∧ (∀ j, (G j).IsHomogeneous d) ∧ gen (w910061 (algebraMap (𝓞 K) K) G) = gen (w553143 d F) ∧
    (∃ α, F.coeff α ≠ 0 ∧ IsIntegral ℤ (D / F.coeff α)) ∧ (∀ t ∈ Z, ∃ x : 𝓞 K, φ x = D * t) ∧
    w535378 Z n a b k e' (w910061 (φ.comp (algebraMap (𝓞 K) K)) G) γ ∧ w390519 Z k (w910061 (φ.comp (algebraMap (𝓞 K) K)) G)

def w623070 : Prop := w662380 fun _ c _ _ n d a b K _ _ F => ∀ H : ℝ, 1 ≤ H → (∀ α, v489348 H (F.coeff α)) → ∃ D : ℕ, 0 < D ∧
  (D : ℝ) ≤ w236842 c (finrank ℚ K) H ∧ ∀ (L : Type) [Field L] [NumberField L] [Algebra K L],
    w932892 D fun O : ValuationSubring L => w805518 n d a b O (map (algebraMap K L) F)

def w216933 : Prop := w662380 fun _ c _ _ n d a b K _ _ F => ∀ H : ℝ, 1 ≤ H → (∀ α, v489348 H (F.coeff α)) → ∃ D : ℕ, 0 < D ∧
  (D : ℝ) ≤ w236842 c (finrank ℚ K) H ∧ ∀ O : ValuationSubring K, w623087 n a b O (D : K) (w001567 d F)

def w491795 : Prop := w662380 fun _ c s N _ d _ _ K _ _ F => ∀ H : ℝ, 1 ≤ H →
  (∀ (g : Matrix (Fin N) (Fin N) K), (∀ α, v489348 H (F.coeff α)) → (∀ i j, v489348 H (g i j)) →
    ∀ α, v489348 (c * H ^ c) ((w547636 g F).coeff α)) ∧ ((∀ α, v074912 H (F.coeff α)) → ∃ t : ℕ, 0 < t ∧ (t : ℝ) ≤ c * H ^ c ∧
      ∀ α, v489348 (c * H ^ c) ((C ((t : K) ^ ((s + 1) * d)) * F).coeff α))

def w929838 : Prop := w662380 fun σ c _ N n d a b K _ _ F => ∀ (M : ℕ) (H : ℝ), 0 < M → 1 ≤ H →
  (w932892 M fun O => w279385 n d a b O F) → w216535 (σ * finrank ℚ K) H F →
    ∃ g : GL (Fin N) K, ∀ α, v489348 (w236842 c (finrank ℚ K) (M * |(discr K : ℝ)| * H)) ((w547636 g.val F).coeff α)

def w738540 : Prop := w662380 fun _ c _ N n d a b K _ _ F => 0 < b → ∀ (M : ℕ) (g : GL (Fin N) K) (H : ℝ), 1 ≤ H →
  (w932892 M fun O => w279385 n d a b O F) → (∀ α, v489348 H ((w547636 g.val F).coeff α)) →
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ w236842 c (finrank ℚ K) H ∧ w956267 M D g

def w136643 : Prop := w686899 fun σ c => ∀ N ≤ σ, ∀ (K : Type) [Field K] [NumberField K] (M D : ℕ) (g : GL (Fin N) K),
  0 < D → w956267 M D g → ∃ (γ : GL (Fin N) K) (t : ℕ), 0 < t ∧ (t : ℝ) ≤ w236842 c (finrank ℚ K) |(discr K : ℝ)| ∧
    w956267 (M * t) 1 (g * γ) ∧ ∀ i j, v489348 (w236842 c (finrank ℚ K) (D * |(discr K : ℝ)|)) ((D : K) * γ.val i j)

def w777514 : Prop := ∃ c₁ : ℕ → ℕ, Computable c₁ ∧ w662380 fun σ c _ N n d a b K _ _ F => 0 < b → ∀ (M : ℕ) (H : ℝ), 0 < M →
  1 ≤ H → (w932892 M fun O => w279385 n d a b O F) → w216535 (σ * finrank ℚ K) H F → ∃ (g : GL (Fin N) K) (t : ℕ), 0 < t ∧
    (t : ℝ) ≤ w236842 (c₁ N) (finrank ℚ K) |(discr K : ℝ)| ∧ w956267 (M * t) 1 g ∧
      ∀ α, v074912 (w236842 c (finrank ℚ K) (M * |(discr K : ℝ)| * H)) ((w547636 g.val F).coeff α)

def w370456 (ok : ℕ → ℕ → ℕ → Prop) : Prop := w662380 fun σ c _ N n d a b K _ _ F => ok b (finrank ℚ K) σ → ∀ M : ℕ, 0 < M →
  (w932892 M fun O => w279385 n d a b O F) →
    ∃ g : GL (Fin N) K, ∀ α, v489348 (w236842 c (finrank ℚ K) (M * |(discr K : ℝ)|)) ((w547636 g.val F).coeff α)

def w565188 : Prop := w662380 fun _ c _ N n d a b K _ _ F => ∀ S : Finset (HeightOneSpectrum (𝓞 K)),
  w887255 n d a b (w001567 d F) → (∀ v ∉ S, w060234 n d a b (v.valuation K).valuationSubring (w001567 d F)) →
    ∃ (u : Kˣ) (g : GL (Fin N) K) (t : ℕ), 0 < t ∧ (t : ℝ) ≤ w236842 c (finrank ℚ K) |(discr K : ℝ)| ∧
      w932892 (t * ∏ w ∈ S, Ideal.absNorm w.asIdeal) fun O => w279385 n d a b O (C (u : K) * w547636 g.val F)

def w675044 (ok : ℕ → ℕ → ℕ → Prop) : Prop := w686899 fun σ c => ∀ (N n d a b : ℕ) (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))) (I : Ideal (v288669 N K)), N + d + a + b ≤ σ → 0 < a → ok b (finrank ℚ K) σ →
  w887255 n d a b I → w958147 I → (∀ v ∉ S, w060234 n d a b (v.valuation K).valuationSubring I) →
    ∃ (g : GL (Fin N) K) (G : Set (v288669 N K)), (∀ f, f ∈ move g I ↔ v795985 (Ideal.span G) f) ∧
      ∀ f ∈ G, f.IsHomogeneous d ∧ ∀ α, Height.logHeight₁ (f.coeff α) ≤ (2 * finrank ℚ K) ^ c * w341306.w063834.v966035 S

def w450467 : Prop := ∀ (N d : ℕ) (K : Type) [Field K] [NumberField K] (B : ℝ), 1 ≤ B →
  ∃ T : Finset (Ideal (v288669 N K)), (T.card : ℝ) ≤ Real.exp (16 * finrank ℚ K ^ 2 * ((d + 1) ^ N) ^ 2 * B) ∧ ∀ J, J ∈ T ↔
    ∃ G : Set (v288669 N K), (∀ f, f ∈ J ↔ v795985 (Ideal.span G) f) ∧
      ∀ f ∈ G, f.IsHomogeneous d ∧ ∀ α, Height.logHeight₁ (f.coeff α) ≤ B

end w675311.E
