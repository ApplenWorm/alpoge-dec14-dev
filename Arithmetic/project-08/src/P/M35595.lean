module
public import P.M09629

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial IntermediateField w439130.V w439130.V.w618655 w351061 w387988.w233111

section Defs
variable {F K : Type} [Field F] [Field K] [Algebra F K]

def w146028 (F : Type) [Field F] [Algebra F K] (t : K) (d : ℕ) : Set K :=
  {f | IsIntegral (Algebra.adjoin F {t}) f ∧ IsIntegral (Algebra.adjoin F {t⁻¹}) (f / t ^ d)}

def w296466 (D : Derivation F K K) (t : K) (r : F[X]) (e i : ℕ) (f : K) : K :=
  (e : K) * (aeval t r * D f) + (i : K) * (aeval t (derivative r) * f)

def w747323 (D : Derivation F K K) (t : K) (r : F[X]) (i : ℕ) : ℕ → K → K
  | 0 => id
  | n + 1 => w296466 D t r (n + 1) i ∘ w747323 D t r i n

def w950323 (D : Derivation F K K) (t : K) (r : F[X]) (n : ℕ) : ℕ → K → K
  | 0 => id
  | M + 1 => w950323 D t r n M ∘ w747323 D t r (M + 1) n

end Defs

variable (G : ℕ → ℕ)

def w713335 : Prop := ∀ G : ℕ → ℕ, w767388 G → ∀ (F K : Type) [Field F] [NumberField F]
  [Field K] [Algebra F K] (P₀ : F[X][X]) (t₀ y₀ : K) (g : ℕ) (H : ℝ), w030724 F K →
  w887255 P₀ t₀ y₀ → w027929 P₀ g → v319926 P₀ ≤ H →
    ∃ (t y : K) (P : F[X][X]) (e : ℕ), w887255 P t y ∧ P.Monic ∧ w027929 P (G^[3] g) ∧
      v319926 P ≤ G^[3] g * (1 + H) ∧ e ≤ G^[3] g ∧
      v208099 F t y (G^[3] g) (G^[3] g * (1 + H)) t₀ ∧ v208099 F t y (G^[3] g) (G^[3] g * (1 + H)) y₀ ∧
      IsIntegral (Algebra.adjoin F {t⁻¹}) (y / t ^ e) ∧
      ∀ f : K, IsIntegral (Algebra.adjoin F {t⁻¹}) f → ∃ (q : F[X]) (c : ℕ → F[X]), q.eval 0 ≠ 0 ∧
        aeval t⁻¹ q * f = ∑ j ∈ Finset.range P.natDegree, aeval t⁻¹ (c j) * (y / t ^ e) ^ j

def w883573 : Prop := w648276 → w861408 → w187995 → ∀ G : ℕ → ℕ, w767388 G →
  w592678 G → ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (t y : K)
  (P : F[X][X]) (e g : ℕ) (H : ℝ), w030724 F K → w887255 P t y → P.Monic → w027929 P (G^[3] g) →
  v319926 P ≤ G^[3] g * (1 + H) → e ≤ G^[3] g → 0 ≤ H →
  IsIntegral (Algebra.adjoin F {t⁻¹}) (y / t ^ e) →
  (∀ f : K, IsIntegral (Algebra.adjoin F {t⁻¹}) f → ∃ (q : F[X]) (c : ℕ → F[X]), q.eval 0 ≠ 0 ∧
    aeval t⁻¹ q * f = ∑ j ∈ Finset.range P.natDegree, aeval t⁻¹ (c j) * (y / t ^ e) ^ j) →
    ∃ 𝓑 : v354052 F K, 𝓑.t = t ∧
      (∀ f : K, IsIntegral (Algebra.adjoin F {𝓑.t}) f →
        ∃ c : Fin (𝓑.m + 1) → F[X], f = ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l) ∧
      (∀ f : K, IsIntegral (Algebra.adjoin F {𝓑.t⁻¹}) f →
        ∃ c : Fin (𝓑.m + 1) → F[X], f = ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l)) ∧
      Fintype.card 𝓑.v185394 ≤ w126701 G g ∧ (∀ l, 𝓑.d l ≤ w126701 G g) ∧
      (∀ l, v208099 F t y (w126701 G g) (w126701 G g * (1 + H)) (𝓑.ω l) ∧
        v208099 F t y (w126701 G g) (w126701 G g * (1 + H)) (𝓑.dual l)) ∧
      ∀ l l' a j, ht ((𝓑.table l l' a).coeff j) ≤ w126701 G g * (1 + H)

def w785191 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (P : F[X][X]) (t y : K) (g : ℕ) (H : ℝ), w887255 P t y → P.Monic → w027929 P g →
  v319926 P ≤ H → P.discr ≠ 0 ∧ P.discr.natDegree ≤ 2 * g ^ 2 ∧
    (∀ j, ht (P.discr.coeff j) ≤ G g * (1 + H)) ∧ ∃ r : F[X], Squarefree r ∧ r ∣ P.discr ∧
      P.discr ∣ r ^ P.discr.natDegree ∧ ∀ j, ht (r.coeff j) ≤ G g * (1 + H)

def w852641 : Prop := ∀ (F K : Type) [Field F] [CharZero F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y : K) (r : F[X]) (D : Derivation F K K) (k : ℕ) (O : ValuationSubring K),
  w030724 F K → w887255 P t y → P.Monic → D t = 1 → Squarefree r → P.discr ∣ r ^ k →
  (∀ c : F, algebraMap F K c ∈ O) → t ∈ O →
    (O.valuation (aeval t r) = 1 → ∀ f ∈ O, D f ∈ O) ∧
    (O.valuation (aeval t r) < 1 → ∃ (e : ℕ) (π : K), 0 < e ∧ e ≤ P.natDegree ∧ π ≠ 0 ∧
      O.valuation π < 1 ∧ (∀ f : K, f ≠ 0 → ∃ m : ℤ, O.valuation f = O.valuation π ^ m) ∧
      O.valuation (aeval t r) = O.valuation π ^ e ∧
      ∀ (f : K) (m : ℤ), f ≠ 0 → O.valuation f = O.valuation π ^ m →
        O.valuation (aeval t r * D f - (m : K) / e * (aeval t (derivative r) * f)) <
          O.valuation f)

def w147287 : Prop := ∀ (F K : Type) [Field F] [CharZero F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y : K) (r : F[X]) (D : Derivation F K K) (k M : ℕ), w030724 F K →
  w887255 P t y → P.Monic → D t = 1 → Squarefree r → P.discr ∣ r ^ k →
  P.natDegree * P.discr.natDegree ≤ M → ∀ (f : K) (A : F[X][X]),
    aeval t P.discr * f = A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y →
      IsIntegral (Algebra.adjoin F {t}) (w950323 D t r P.natDegree M f)

def w561271 : Prop := ∀ (F K : Type) [Field F] [CharZero F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y : K) (r : F[X]) (D : Derivation F K K) (k M : ℕ), w030724 F K →
  w887255 P t y → P.Monic → D t = 1 → Squarefree r → P.discr ∣ r ^ k →
  P.natDegree * P.discr.natDegree ≤ M → ∀ x : K, IsIntegral (Algebra.adjoin F {t}) x →
    ∃ (A : F[X][X]) (c : ℕ → ℕ → F), x = A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y +
      ∑ j ∈ Finset.range P.natDegree, ∑ i ∈ Finset.range (2 * P.discr.natDegree),
        algebraMap F K (c j i) * w950323 D t r P.natDegree M (t ^ i * y ^ j / aeval t P.discr)

def w454655 : Prop := ∀ G : ℕ → ℕ, w767388 G → w592678 G → ∀ (F K : Type) [Field F]
  [NumberField F] [Field K] [Algebra F K] (P : F[X][X]) (t y : K) (r : F[X]) (D : Derivation F K K)
  (g M : ℕ) (H : ℝ), w887255 P t y → D t = 1 → w027929 P g → v319926 P ≤ H → 0 ≤ H →
  P.discr ≠ 0 → P.discr.natDegree ≤ g → r.natDegree ≤ g → M ≤ g →
  (∀ j, ht (P.discr.coeff j) ≤ H) → (∀ j, ht (r.coeff j) ≤ H) →
    ∀ i j, i < 2 * P.discr.natDegree → j < P.natDegree →
      v208099 F t y (G^[(g + 2) ^ 9] g) (G^[(g + 2) ^ 9] g * (1 + H))
        (w950323 D t r P.natDegree M (t ^ i * y ^ j / aeval t P.discr))

def w419068 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y : K) (e g : ℕ) (H : ℝ) (ι : Type) [Fintype ι] (f : ι → K), w030724 F K →
  w887255 P t y → P.Monic → w027929 P g → v319926 P ≤ H → e ≤ g → Fintype.card ι ≤ g →
  IsIntegral (Algebra.adjoin F {t⁻¹}) (y / t ^ e) →
  (∀ x : K, IsIntegral (Algebra.adjoin F {t⁻¹}) x → ∃ (q : F[X]) (c : ℕ → F[X]), q.eval 0 ≠ 0 ∧
    aeval t⁻¹ q * x = ∑ j ∈ Finset.range P.natDegree, aeval t⁻¹ (c j) * (y / t ^ e) ^ j) →
  (∀ i, IsIntegral (Algebra.adjoin F {t}) (f i) ∧ v208099 F t y g H (f i)) →
  (∀ x : K, IsIntegral (Algebra.adjoin F {t}) x → ∃ (A : F[X][X]) (c : ι → F),
    x = A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y + ∑ i, algebraMap F K (c i) * f i) →
    ∀ d : ℕ, ∃ s : Finset K, s.card ≤ G (g + d) ∧
      (∀ b ∈ s, b ∈ w146028 F t d ∧ v208099 F t y (G (g + d)) (G (g + d) * (1 + H)) b) ∧
      ∀ x ∈ w146028 F t d, x ∈ Submodule.span F (s : Set K)

def w872533 : Prop := ∀ (F K : Type) [Field F] [CharZero F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y : K) (D : ℕ) (s : ℕ → Finset K), w030724 F K → w887255 P t y → P.Monic →
  (∀ j < P.natDegree, IsIntegral (Algebra.adjoin F {t⁻¹}) (y ^ j / t ^ D)) →
  (∀ d ≤ D, (∀ b ∈ s d, b ∈ w146028 F t d) ∧
    ∀ x ∈ w146028 F t d, x ∈ Submodule.span F (s d : Set K)) →
    ∃ 𝓑 : v354052 F K, 𝓑.t = t ∧
      (∀ f : K, IsIntegral (Algebra.adjoin F {𝓑.t}) f →
        ∃ c : Fin (𝓑.m + 1) → F[X], f = ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l) ∧
      (∀ f : K, IsIntegral (Algebra.adjoin F {𝓑.t⁻¹}) f →
        ∃ c : Fin (𝓑.m + 1) → F[X], f = ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l)) ∧
      (∀ l, 𝓑.d l ≤ D) ∧ 𝓑.ω 0 = 1 ∧ ∀ l, l ≠ 0 → ∃ b ∈ s (𝓑.d l),
        𝓑.ω l = b - ((Algebra.trace F⟮t⟯ K b : F⟮t⟯) : K) / (P.natDegree : K)

def w989837 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : v354052 F K) (P : F[X][X]) (y : K) (g : ℕ) (H : ℝ), w030724 F K → w887255 P 𝓑.t y →
  P.Monic → w027929 P g → v319926 P ≤ H → (∀ l, 𝓑.d l ≤ g) →
    (∀ b, v208099 F 𝓑.t y g H b → v208099 F 𝓑.t y (G g) (G g * (1 + H))
      (b - ((Algebra.trace F⟮𝓑.t⟯ K b : F⟮𝓑.t⟯) : K) / (P.natDegree : K))) ∧
    ((∀ l, v208099 F 𝓑.t y g H (𝓑.ω l)) → (∀ l, v208099 F 𝓑.t y (G g) (G g * (1 + H)) (𝓑.dual l)) ∧
      ∀ l l' a j, ht ((𝓑.table l l' a).coeff j) ≤ G g * (1 + H))

def w857685 : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → w785191 G'
def w448849 : Prop := w187995 → w852641
def w188781 : Prop := w852641 → w147287
def w653823 : Prop := w852641 → w561271
def w692434 : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → w419068 G'
def w600222 : Prop := w861408 → w872533
def w673819 : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → w989837 G'

def w644885 : Prop := w857685 → w448849 →
  w188781 → w653823 → w454655 → w692434 → w600222 →
  w673819 → w883573

def w998966 : Prop := w713335 → w883573 → w758358

end w387988.w897473
