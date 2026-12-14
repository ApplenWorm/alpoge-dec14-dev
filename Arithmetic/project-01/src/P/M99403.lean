import P.M78502
import P.M97223

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module
open Filter hiding map

namespace w341306.w618655

section w731238
variable {ι κ L : Type} [Fintype ι] [Field L] {p c : ℕ}

def v116123 {b : ℕ} (a : (Fin b → Option ι) → ℤ) : MvPolynomial ι ℤ := ∑ w, C (a w) * ∏ j, (w j).elim 1 X

def w689164 (b : ℕ) (P : MvPolynomial ι ℤ) : Prop := ∃ a : (Fin b → Option ι) → ℤ, (∀ w, (a w).natAbs ≤ b) ∧ P = v116123 a

def Val (b : ℕ) (y : ι → L) (t : L) : Prop := ∃ P, w689164 b P ∧ aeval y P = t

def w787591 (b : ℕ) (y : ι → L) (t : L) : Prop := ∃ s, s ≠ 0 ∧ Val b y s ∧ Val b y (s * t)

def w851393 (b : ℕ) (y : ι → L) (t : L) : Prop := ∃ a : Fin b → L, a ≠ 0 ∧ (∀ k, Val b y (a k)) ∧ ∑ k, a k * t ^ (k : ℕ) = 0

def v810589 (E : ℕ) (τ : ι → L) : Prop := ∀ P, w689164 E P → aeval τ P = 0 → P = 0

def v375591 (b : ℕ) (τ : ι → L) (u : L) (v : ι → L) : Prop := ∃ R : MvPolynomial (Option ι) ℤ, w689164 b R ∧
  aeval (fun o : Option ι => o.elim u τ) R = 0 ∧ aeval (fun o : Option ι => o.elim u τ) (pderiv none R) ≠ 0 ∧
    ∀ a, aeval (fun o : Option ι => o.elim u τ) (pderiv (some a) R) +
      v a * aeval (fun o : Option ι => o.elim u τ) (pderiv none R) = 0

def w310941 (b : ℕ) (y : ι → L) (h h' : Fin c → κ → L) : Prop := ∀ k : Fin c → κ, ∃ N ≤ b, 0 < N ∧ ∃ Q : Fin c → L,
  (∀ j, Val b (Sum.elim y (Sum.elim (fun j => h j (k j)) fun j => h' j (k j))) (Q j)) ∧ (N : L) = ∑ j, h j (k j) * Q j

def v511422 (u : Fin p → L) (v : Fin p → Fin p → L) : L := (Matrix.of fun a i => v a i / u i).det

def w641148 (s : L) (τ u : Fin p → L) (ξ : L) : Option (Fin p) ⊕ Option (Fin p ⊕ Fin p) → L :=
  Sum.elim (fun i => s / i.elim 1 τ) fun o => o.elim ξ⁻¹ (Sum.elim u fun i => (u i)⁻¹)

def w138718 (E b : ℕ) (y : ι → L) (τ : Fin p → L) : Prop := ∃ c ≤ b, ∃ m ≤ b, ∃ (u : Fin c → Fin p → L)
  (v : Fin c → Fin p → Fin p → L) (ξ : Fin c → L) (f : L), v810589 E τ ∧ f ≠ 0 ∧ w787591 b y f ∧ (∀ a, τ a ≠ 0 ∧ w787591 b y (τ a)) ∧
  (∀ j, ξ j ≠ 0 ∧ v511422 (u j) (v j) ≠ 0 ∧ w787591 b y (ξ j) ∧ ∀ i, w787591 b y (u j i) ∧ v375591 b τ (u j i) fun a => v j a i) ∧
  w310941 b (fun _ : Unit => (0 : L)) (fun j (i : Option (Fin p)) => v511422 (u j) (v j) ^ m / f / i.elim 1 τ) (fun _ _ => 0) ∧
  w310941 b y (fun j => w641148 ((v511422 (u j) (v j) * ξ j) ^ m / f) τ (u j) (ξ j)) fun j => Sum.elim (fun _ => 0) fun _ => (ξ j)⁻¹

def w808923 {n : ℕ} (E b : ℕ) (F : MvPolynomial (Fin n) L) (y : ι → L) : Prop := ∃ p ≤ b, ∃ τ : Fin p → L,
  w138718 E b y τ ∧ ∃ g g' : Matrix (Fin n) (Fin n) L, g * g' = 1 ∧ (∀ i j, w851393 b y (g i j)) ∧
    ∀ α, w851393 b τ ((subst g F).coeff α)

end w731238

abbrev w529675 (n d N : ℕ) : Type := (Fin d → Fin n) ⊕ (Fin n × Fin n) × (Fin N → Option (Fin n))

section
variable {n d N : ℕ} {A : Type} [CommRing A]

def w596710 (y : w529675 n d N → A) : MvPolynomial (Fin n) A := ∑ w : Fin d → Fin n, C (y (.inl w)) * ∏ j, X (w j)

def w228827 (y : w529675 n d N → A) (i j : Fin n) : MvPolynomial (Fin n) A :=
  ∑ w : Fin N → Option (Fin n), C (y (.inr ((i, j), w))) * ∏ k, (w k).elim 1 X

def w418408 (y : w529675 n d N → A) : Prop := ∀ i, X i ^ N = ∑ j, w228827 y i j * pderiv j (w596710 y)
end

def w686899 (P : ℕ → ℕ → Prop) : Prop := ∃ c : ℕ → ℕ, Computable c ∧ ∀ σ, P σ (c σ)

def w087046 : Prop := ∀ f g : ℕ → ℕ, (Primrec f → Primrec g → (Primrec fun σ => f σ + g σ) ∧ (Primrec fun σ => f σ * g σ) ∧
    (Primrec fun σ => f σ ^ g σ) ∧ Primrec fun σ => (f σ).factorial) ∧ (Computable f → Computable g →
  (Computable fun σ => f σ + g σ) ∧ (Computable fun σ => f σ * g σ) ∧ (Computable fun σ => f σ ^ g σ) ∧
    Computable fun σ => (f σ).factorial)

def w903617 : Prop := ∀ (ι : Type) [Fintype ι] (P : MvPolynomial ι ℤ) (b : ℕ),
  (P.totalDegree ≤ b → (∀ α, (P.coeff α).natAbs ≤ b) → w689164 b P) ∧ (∀ᶠ b' in atTop, w689164 b' P) ∧ (w689164 b P →
    (∀ b', b ≤ b' → w689164 b' P) ∧ P.totalDegree ≤ b ∧ ∑ α ∈ P.support, (P.coeff α).natAbs ≤ b * (Fintype.card ι + 1) ^ b)

def v686540 : Prop := ∀ (ι L : Type) [Fintype ι] [Field L] [CharZero L] (y : ι → L) (t : L),
  (t ∈ IntermediateField.adjoin ℚ (Set.range y) → ∀ᶠ b in atTop, w787591 b y t) ∧
  (IsAlgebraic (IntermediateField.adjoin ℚ (Set.range y)) t → (∀ᶠ b in atTop, w851393 b y t) ∧
    ∀ [DecidableEq ι] (D : ι → Derivation ℚ L L), (∀ a i, D a (y i) = if a = i then 1 else 0) →
      ∀ᶠ b in atTop, v375591 b y t fun a => D a t)

def v518328 : Prop := ∀ (ι K L : Type) [Fintype ι] [Field K] [Field L] (φ : K →+* L) (E b p : ℕ) (y : ι → K),
  (∀ t, w851393 b (φ ∘ y) (φ t) ↔ w851393 b y t) ∧ ∀ τ' : Fin p → L, w138718 E b (φ ∘ y) τ' ↔ ∃ τ, τ' = φ ∘ τ ∧ w138718 E b y τ

def w251307 : Prop := ∀ (ι κ L : Type) [Fintype ι] [Field L] [CharZero L] (b c : ℕ) (y : ι → L) (h h' : Fin c → κ → L)
  (w : AbsoluteValue L ℝ), w310941 b y h h' → (∀ i, w (y i) ≤ 1) →
  (IsNonarchimedean w → ∃ j, ∀ k, w (h' j k) ≤ 1 → w (b.factorial : L) ≤ w (h j k)) ∧
    ((∀ N : ℕ, 0 < N → 1 ≤ w N) → ∃ j, ∀ k, w (h' j k) ≤ 1 →
      1 ≤ (c * b * (Fintype.card ι + 2 * c + 1) ^ b + 1 : ℕ) * w (h j k))

def w898485 : Prop := ∀ (ι κ L : Type) [Fintype ι] [Finite κ] [Field L] [CharZero L] (c : ℕ) (y : ι → L)
  (h h' : Fin c → κ → L), (∀ O : ValuationSubring L, Over ℚ O → (∀ i, y i ∈ O) →
    ∃ j, ∀ k, h' j k ∈ O → 1 ≤ O.valuation (h j k)) → ∀ᶠ b in atTop, w310941 b y h h'

def v174840 : Prop := ∀ (ι K : Type) [Fintype ι] [Field K] [CharZero K] (p m : ℕ) (y : ι → K) (τ : Fin p → K) (f : K),
  AlgebraicIndependent ℚ τ → (∀ O : ValuationSubring K, Over ℚ O →
    ∃ ρ, Frame ℚ O {z | (∀ i, y i ∈ O) → O.valuation z = 1} τ ρ ∧ ∀ i, f * v122109 τ i * ρ ^ m ∈ O) →
  ∃ (c : ℕ) (u : Fin c → Fin p → K) (ξ : Fin c → K) (D : Fin c → Fin p → Derivation ℚ K K),
    (∀ j, ξ j ≠ 0 ∧ v511422 (u j) (fun a i => D j a (u j i)) ≠ 0 ∧ (∀ a i, D j a (τ i) = if a = i then 1 else 0) ∧
      ∀ i, u j i ∈ IntermediateField.adjoin ℚ (Set.range τ)) ∧
    ∀ O : ValuationSubring K, Over ℚ O → ∃ j, ξ j ∈ O ∧
      (∀ i, f * v122109 τ i / (v511422 (u j) (fun a i => D j a (u j i)) * ξ j) ^ m ∈ O) ∧
        ((∀ i, y i ∈ O) → O.valuation (ξ j) < 1 ∨ ∀ i, O.valuation (u j i) = 1)

def w579518 : Prop := ∀ (ι K : Type) [Fintype ι] [Field K] [CharZero K] (p m : ℕ) (y : ι → K) (τ : Fin p → K)
  (f : K), IntermediateField.adjoin ℚ (Set.range y) = ⊤ → AlgebraicIndependent ℚ τ → f ≠ 0 →
  (∀ O : ValuationSubring K, Over ℚ O →
    ∃ ρ, Frame ℚ O {z | (∀ i, y i ∈ O) → O.valuation z = 1} τ ρ ∧ ∀ i, f * v122109 τ i * ρ ^ m ∈ O) →
      ∀ᶠ b in atTop, ∀ E, w138718 E b y τ

def w269634 : Prop := ∀ (n d N : ℕ) (A : Type) [CommRing A], (∀ y : w529675 n d N → A, (w596710 y).IsHomogeneous d ∧
    (w418408 y → w209013 (w596710 y)) ∧ ∀ (B : Type) [CommRing B] (φ : A →+* B), w596710 (φ ∘ y) = map φ (w596710 y) ∧
      (w418408 y → w418408 (φ ∘ y)) ∧ (Function.Injective φ → w418408 (φ ∘ y) → w418408 y)) ∧
  ∀ (F : MvPolynomial (Fin n) A) (G : Fin n → Fin n → MvPolynomial (Fin n) A), F.IsHomogeneous d →
    (∀ i j, (G i j).totalDegree ≤ N) → ∃ y : w529675 n d N → A, w596710 y = F ∧ w228827 y = G

def v875870 : Prop := ∀ (n d N : ℕ) (y : w529675 n d N → ℂ), 3 ≤ d → w418408 y → ∀ᶠ b in atTop, ∀ E, w808923 E b (w596710 y) y

def v587365 : Prop := ∀ E : ℕ → ℕ, Primrec E → w686899 fun σ c => ∀ n ≤ σ, ∀ d ≤ σ, ∀ N ≤ σ, ∀ y : w529675 n d N → ℂ,
  3 ≤ d → w418408 y → ∃ b ≤ c, w808923 (E b) b (w596710 y) y

def w210951 : Prop := ∀ (b : ℕ) (ι K : Type) [Fintype ι] [Field K] [NumberField K] (τ : ι → K) (u : K) (v : ι → K),
  v375591 b τ u v → Height.logHeight₁ u ≤ b * ∑ a, Height.logHeight₁ (τ a) + finrank ℚ K * (b * (Fintype.card ι + 4))

def w181619 : Prop := ∃ E : ℕ → ℕ, Primrec E ∧ w686899 fun σ c => ∀ (b p N : ℕ) (ι K : Type) [Fintype ι] [Field K]
  [NumberField K] (y : ι → K) (τ : Fin p → K), b ≤ σ → p ≤ b → 0 < N → w138718 (E b) b y τ →
  (∀ O : ValuationSubring K, O.valuation (N : K) = 1 → ∀ i, y i ∈ O) →
    ∀ a, Height.logHeight₁ (τ a) ≤ (2 * finrank ℚ K) ^ c * (1 + Real.log N + Real.log |(discr K : ℝ)|)

def w733951 : Prop := ∀ (n e : ℕ) (L : Type) [Field L] (P : Fin n → MvPolynomial (Fin n) L), 0 < e →
  (∀ j, (P j).IsHomogeneous e) → (∀ i, ∃ k : ℕ, X i ^ k ∈ Ideal.span (Set.range P)) →
    ∀ i, X i ^ (n * e + 1) ^ n ∈ Ideal.span (Set.range P)

def w141076 : Prop := w686899 fun σ c => ∀ n ≤ σ, ∀ d ≤ σ, 2 ≤ d → ∃ e : w711835 n d, e.N ≤ c ∧ d ≤ e.N ∧
  (∀ l i j, (e.G l i j).IsHomogeneous (e.N - (d - 1))) ∧ ∀ (F : w704041 n) (H : ℝ), 1 ≤ H → (∀ α, ‖F.coeff α‖ ≤ H) →
    ∀ l, ‖val F (e.φ l)‖ ≤ c * H ^ c ∧ ∀ i j β, ‖val F ((e.G l i j).coeff β)‖ ≤ c * H ^ c

def w063965 : Prop := ∀ (n d N : ℕ) (e : w711835 n d) (K : Type) [Field K] [CharZero K] (F : MvPolynomial (Fin n) K), 0 < d →
  0 < N → (∀ l i j, (e.G l i j).totalDegree ≤ e.N) → F.IsHomogeneous d → w085875 N F → ∃ y : w529675 n d e.N → K,
    w596710 y = F ∧ w418408 y ∧ ∀ O : ValuationSubring K, O.valuation ((N * d : ℕ) : K) = 1 → ∀ i, y i ∈ O

def w236842 (c r : ℕ) (H : ℝ) : ℝ := (2 * H) ^ (2 * r) ^ c

def w899759 : Prop := ∀ (c c' r r' k : ℕ) (H H' : ℝ), 1 ≤ r → 1 ≤ H → H ≤ w236842 c r H ∧ (k : ℝ) ≤ w236842 k r H ∧
  (c ≤ c' → r ≤ r' → H ≤ H' → w236842 c r H ≤ w236842 c' r' H') ∧ w236842 c r H * w236842 c' r H ≤ w236842 (c + c' + 1) r H ∧
  w236842 c r H ^ k ≤ w236842 (c + k) r H ∧ w236842 c r H ^ r ≤ w236842 (c + 1) r H ∧
  (r' ≤ k * r → w236842 c r' (w236842 c' r H) ≤ w236842 (c * (k + 1) + c' + 1) r H ∧ (r'.factorial : ℝ) ≤ w236842 (2 * k + 2) r H) ∧
  Real.exp ((2 * r) ^ c * (1 + Real.log H)) ≤ w236842 (c + 1) r H ∧ r * Real.log (w236842 c r H) ≤ (2 * r) ^ (c + 1) * (1 + Real.log H)

def w459989 : Prop := w686899 fun σ c => ∀ b ≤ σ, ∀ p ≤ σ, ∀ (L : Type) [Field L] [NumberField L] (a : Fin p → L) (y : L)
  (H : ℝ), 1 ≤ H → (∀ i, v074912 H (a i)) → w851393 b a y → v074912 (w236842 c (finrank ℚ L) H) y

def w229169 : Prop := w686899 fun σ c => ∀ n ≤ σ, ∀ d ≤ σ, 3 ≤ d → ∀ (K : Type) [Field K] [NumberField K]
  (N : ℕ) (F : MvPolynomial (Fin n) K), 0 < N → F.IsHomogeneous d → w085875 N F →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (g : GL (Fin n) L), finrank ℚ L ≤ c * finrank ℚ K ∧
      ∀ α, v074912 (w236842 c (finrank ℚ K) (N * |(discr K : ℝ)|)) ((subst g.val (map (algebraMap K L) F)).coeff α)

def w394098 : Prop := w686899 fun σ c => ∀ n ≤ σ, ∀ d ≤ σ, 2 ≤ d → ∀ (L : Type) [Field L] [NumberField L]
  (F : MvPolynomial (Fin n) L) (H : ℝ), 1 ≤ H → F.IsHomogeneous d → w209013 F → (∀ α, v074912 H (F.coeff α)) →
    ∃ b D : ℕ, 0 < b ∧ 0 < D ∧ (D : ℝ) ≤ w236842 c (finrank ℚ L) H ∧ ∀ (L' : Type) [Field L'] [Algebra L L'],
      w733139 d D (w236842 c (finrank ℚ L) H) (map (algebraMap L L') (C ((b : L) ^ d) * F))

def w531029 : Prop := w686899 fun σ c => ∀ n ≤ σ, ∀ d ≤ σ, ∀ (F : w704041 n) (H : ℝ), F.IsHomogeneous d → 1 ≤ H →
  (∀ g : GL (Fin n) ℂ, 3 ≤ d → v559251 d H F → v559251 d H (subst g.val F) → ∀ i j, ‖g.val i j‖ ≤ c * H ^ 2) ∧
    ∀ (g : Matrix (Fin n) (Fin n) ℂ) (B : ℝ), (∀ α, ‖F.coeff α‖ ≤ H) → 1 ≤ B → (∀ i j, ‖g i j‖ ≤ B) →
      ∀ α, ‖(subst g F).coeff α‖ ≤ c * H * B ^ d

def w032391 : Prop := ∀ (m : ℕ) (M V : Type) [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] (Q : M →+ V), finrank ℤ M = m → (∀ x, x ≠ 0 → 1 ≤ ‖Q x‖) →
    ∃ b : Basis (Fin m) ℤ M, ∀ x j, |(b.repr x j : ℝ)| ≤ (6 * m + 13) ^ m * ‖Q x‖

def w358172 : Prop := w686899 fun σ c => ∀ n ≤ σ, ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois ℚ L] (g : GL (Fin n) L) (b N : ℕ) (B : ℝ), 0 < b → 0 < N →
  (∀ (s : L ≃ₐ[K] L) i j, IsIntegral ℤ ((b : L) * ((g⁻¹).val * g.val.map s) i j) ∧
    ∀ ι : L →+* ℂ, ‖ι (((g⁻¹).val * g.val.map s) i j)‖ ≤ B) →
  (∀ O : ValuationSubring L, O.valuation (N : L) = 1 → ∀ i j, g.val i j ∈ O ∧ (g⁻¹).val i j ∈ O) →
    ∃ γ : GL (Fin n) K, ∀ i j,
      v489348 (w236842 c (finrank ℚ K) 1 * finrank ℚ L ^ 4 * b * N * |(discr K : ℝ)| * B)
        (((g⁻¹).val * γ.val.map (algebraMap K L)) i j)

def w088940 : Prop := w686899 fun σ c => ∀ n ≤ σ, ∀ (K : Type) [Field K] [NumberField K],
  ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (g : HeightOneSpectrum (𝓞 K) → GL (Fin n) K), (∀ v ∉ S, g v = 1) →
    ∃ (γ : GL (Fin n) K) (b : ℕ), 0 < b ∧ (b : ℝ) ≤ w236842 c (finrank ℚ K) |(discr K : ℝ)| ∧
      ∀ (v : HeightOneSpectrum (𝓞 K)) i j,
      v.valuation K (((g v)⁻¹ * γ).val i j) ≤ 1 ∧ v.valuation K ((b : K) * (γ⁻¹ * g v).val i j) ≤ 1

def w370456 : Prop := w686899 fun σ c => ∀ n ≤ σ, ∀ d ≤ σ, 3 ≤ d → ∀ (K : Type) [Field K] [NumberField K],
  ∀ (N : ℕ) (F : MvPolynomial (Fin n) K), 0 < N → F.IsHomogeneous d → w085875 N F →
    ∃ g : GL (Fin n) K, ∀ α, v489348 (w236842 c (finrank ℚ K) (N * |(discr K : ℝ)|)) ((subst g.val F).coeff α)

def w024359 : Prop := ∀ (K : Type) [Field K] [NumberField K] (B : ℝ), 1 ≤ B →
  ∃ T : Finset K, (T.card : ℝ) ≤ Real.exp (16 * finrank ℚ K ^ 2 * B) ∧ ∀ x : K, Height.logHeight₁ x ≤ B → x ∈ T

structure w225322 : Prop where
  C0 : w087046
  C1 : w903617
  w171972 : w903617 → v686540
  w534748 : v518328
  w790561 : w903617 → w251307
  w998768 : w903617 → w898485
  w930921 : v686540 → w898485 → v174840 → w579518
  w570065 : w269634
  w182288 : w711768 → w101886 → v686540 → v518328 → w579518 → w269634 → v875870
  w600746 : w903617 → w210951
  w109557 : w899759
  D1 : w733951
  D2 : w087046 → w733951 → w141076
  w033410 : w711768 → w996879 → w269634 → w063965
  w384949 : w087046 → w899759 → w903617 → w459989
  w799655 : w087046 → w899759 → w711768 → w144199 → v518328 → w269634 → v587365 → w181619 → w141076 → w063965 → w459989 → w229169
  w732818 : w087046 → w899759 → w141076 → w711768 → w625984 → w394098
  w012389 : w087046 → w711768 → w531029
  w391934 : w032391
  w585442 : w087046 → w899759 → w625984 → w032391 → w187995 → w510727 → w358172
  w228289 : w087046 → w899759 → w088940
  w427801 : w087046 → w899759 → w711768 → w625984 → w144199 → w394098 → w888585 → w531029 → w358172 → w229169 → w370456
  w918280 : w087046 → w899759 → w711768 → w625984 → w144199 → w370456 → w441542
  w664246 : w087046 → w899759 → w711768 → w625984 → w394098 → w888585 → w531029 → w032391 → w370456 → w476367
  w619739 : w087046 → w899759 → w629461 → w711768 → w996879 → w625984 → w144199 → w088940 → w370456 → w321121
  w283218 : w144199 → w024359
  w131583 : w087046 → w024359 → w321121 → v028199

end w341306.w618655
