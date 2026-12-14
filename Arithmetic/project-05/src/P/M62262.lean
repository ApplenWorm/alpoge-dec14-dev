module
public import P.M41487
public import P.M57460
public import P.M46856

@[expose] public section

noncomputable section

namespace w387988.w206840

open NumberField IsDedekindDomain Module MvPolynomial w351061 w439130.V.w618655 w804548

section Field

variable {F : Type} [Field F] {d : ℕ}

def w163568 [NumberField F] (g : ℕ) (f : w804548 F d) : Prop :=
  d ≤ g ∧ ∀ e, w602223 g (f.form e)

def w137011 (f : w804548 F d) (β : F) (i : ℕ) (P : Polynomial F) : Prop :=
  P.Monic ∧ P.Separable ∧ P ∣ w754557 (f.w633258 β i) ∧
    ∀ s < i, IsCoprime P (w754557 (f.w633258 β s))

end Field

def w927215 (F : Type) [Field F] [NumberField F] (g n₀ : ℕ) : Prop :=
  ∀ (d : ℕ) (f : w804548 F d) (α : Fin 2 → F) (β : F), 2 ≤ d → w163568 g f → ht β ≤ g →
    α ≠ 0 → ¬ f.w801820 α → f.w598354 β →
      ∀ n ≥ n₀, ∃ v, f.w064166 α β n v

def w509006 (F : Type) [Field F] [NumberField F] (g n₀ : ℕ) : Prop :=
  ∀ (d : ℕ) (f : w804548 F d) (α : Fin 2 → F) (β : F), 2 ≤ d → w163568 g f → ht β ≤ g →
    α ≠ 0 → ¬ f.w801820 α → f.w414736 β →
      ∀ n ≥ n₀, ∃ v, f.w064166 α β n v ∧ w632935 v β (f.v718188 α n)

def w574150 (F : Type) [Field F] [NumberField F] (B : ℕ → ℕ) : Prop :=
  ∀ g, finrank ℚ F ≤ g → w927215 F g (B g)

def w807983 (F : Type) [Field F] [NumberField F] (B : ℕ → ℕ) : Prop :=
  ∀ g, finrank ℚ F ≤ g → w509006 F g (B g)

def w031147 (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F], w436496 g F →
    w927215 F g (B g) ∧ w509006 F g (B g)

def w738388 (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (f : Polynomial ℤ) (α : ℤ), w694128 g f → 2 ≤ f.natDegree →
    (∀ c : ℤ, f ≠ Polynomial.C c * Polynomial.X ^ f.natDegree) →
    (Set.range fun n : ℕ => (fun t => f.eval t)^[n] α).Infinite →
    ∀ n ≥ B g, ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ (fun t => f.eval t)^[n] α ∧
      ∀ m < n, (fun t => f.eval t)^[m] α ≠ 0 → ¬ (p : ℤ) ∣ (fun t => f.eval t)^[m] α

def w600840 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ := w128037 (w126701 (w126701 (w034933 A))) 9

def w506783 : Prop :=
  ∀ (g n : ℕ) (F : Type) [Field F] [NumberField F] (P : MvPolynomial (Fin 2) F),
    P.IsHomogeneous n → w602223 g P → w499515 g (w754557 P)

def w215566 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (d : ℕ) (f : w804548 F d), 1 ≤ d →
    w163568 g f → ∃ q : Fin 2 × Fin 2 → MvPolynomial (Fin 2) F,
      (∀ a, (q a).IsHomogeneous (d - 1) ∧ w602223 (G g) (q a)) ∧
        ∀ k, ∑ j, q (k, j) * f.form j = X k ^ (d - 1 + d)

def w151628 : Prop :=
  ∀ G G', Lift G G' → w506783 → w819450 G → w215566 G'

def w993912 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (d : ℕ) (f : w804548 F d), 1 ≤ d →
    w163568 g f → ∀ x : Fin 2 → F, d * w433031 x ≤ w433031 (f.apply x) + G g

def w186849 : Prop :=
  ∀ G G', Lift G G' → w957452 → w215566 G → w993912 G'

def w934553 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (d : ℕ) (f : w804548 F d) (α : Fin 2 → F),
    finrank ℚ F ≤ g → 2 ≤ d → w163568 g f → α ≠ 0 → ¬ f.w801820 α → ∀ N : ℕ,
      ∑ m ∈ Finset.range N, w433031 (f.v718188 α m) ≤ w433031 (f.v718188 α N) + N * G g ∧
        (G g ≤ N → (2 : ℝ) ^ (N - G g) ≤ w433031 (f.v718188 α N))

def w351838 : Prop := ∀ G G', Lift G G' → w993912 G → w689394 G → w934553 G'

def w943430 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : ℕ → Fin 2 → F) (β : F) (N : ℕ),
    ∃ T : Finset (HeightOneSpectrum (𝓞 F)),
      w698540 T ≤ ∑ m ∈ Finset.range N, w433031 (x m) + N * (ht β + 1) ∧
        ∀ v ∉ T, ∀ m < N, x m 0 ≠ β * x m 1 → ¬ w472901 v β (x m)

def w943351 : Prop :=
  ∀ (P : Type) (Φ : P → P) (β : P), Function.Surjective Φ →
    (∀ y₁ y₂ y₃, w207825.w165175 Φ y₁ → w207825.w165175 Φ y₂ →
      w207825.w165175 Φ y₃ → y₁ ≠ y₂ → y₁ ≠ y₃ → y₂ ≠ y₃ → False) →
    (∃ γ, Φ^[2] γ = β ∧ γ ≠ β) → ∀ D : ℕ, ∃ i ≤ D + 4, ∃ S : Finset P,
      (∀ p ∈ S, w207825.w554545 Φ β i p) ∧ D ≤ S.card

def w984758 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : w804548 F d) (β : F), 2 ≤ d →
    f.w598354 β → ∃ i ≤ 10, ∃ P : Polynomial F, 5 ≤ P.natDegree ∧ w137011 f β i P

def w931600 : Prop := w943351 → w984758

def w072285 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : w804548 F d) (β : F), 2 ≤ d →
    f.w414736 β → ∀ i : ℕ, ∃ x : Fin 2 → AlgebraicClosure F, x ≠ 0 ∧
      f.w689194 β i x ∧ ∀ s < i, aeval x (f.w633258 β s) ≠ 0

def w494692 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : w804548 F d) (β : F), 2 ≤ d →
    f.w414736 β → ∃ i ≤ 8 * d + 12, ∃ s : Finset (AlgebraicClosure F),
      8 ≤ s.card ∧ ∀ a ∈ s, f.w344686 β i a

def w918055 : Prop := w072285 → w494692

def w101216 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : w804548 F d) (β : F) (i : ℕ)
    (s : Finset (AlgebraicClosure F)), s.Nonempty → (∀ a ∈ s, f.w344686 β i a) →
      ∃ P Q : Polynomial F, s.card ≤ P.natDegree ∧ w137011 f β i P ∧
        w754557 (f.w633258 β i) = P * Q ∧ IsCoprime P Q

def w032136 : Prop :=
  ∀ (F : Type) [Field F] (d : ℕ) (f : w804548 F d) (β : F) (i : ℕ), 1 ≤ d →
    w754557 (f.w633258 β i) ≠ 0

def w223863 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (d : ℕ) (f : w804548 F d) (β : F) (i : ℕ),
    w163568 g f → ht β ≤ g → i ≤ g →
      w499515 (G g) (w754557 (f.w633258 β i)) ∧ w499515 (G g) (w754557 (f.w014778 i 1))

def w228631 : Prop :=
  ∀ G G', v383889 1 G G' → w506783 → w068268 G → w223863 G'

def w040307 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (d : ℕ) (f : w804548 F d) (β : F) (i : ℕ)
    (P : Polynomial F), 1 ≤ d → w163568 g f → ht β ≤ g → i ≤ g → w137011 f β i P →
      w499515 (G g) P ∧ ∃ S : Finset (HeightOneSpectrum (𝓞 F)), w698540 S ≤ G g ∧
        ∀ v ∉ S, ∀ a : F, v.valuation F a ≤ 1 → v.valuation F (P.eval a) < 1 →
          w472901 v β (f.apply^[i] ![a, 1]) ∧ ∀ s < i, ¬ w472901 v β (f.apply^[s] ![a, 1])

def w177874 : Prop :=
  ∀ G G', Lift G G' → w276216 → w032136 → w223863 G → w878810 G →
    w820417 G → w995485 G → w040307 G'

def w483904 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (d : ℕ) (f : w804548 F d) (β : F) (i : ℕ)
    (P Q : Polynomial F), 1 ≤ d → w163568 g f → ht β ≤ g → i ≤ g → P.Monic →
      w754557 (f.w633258 β i) = P * Q → IsCoprime P Q →
      ∃ S : Finset (HeightOneSpectrum (𝓞 F)), w698540 S ≤ G g ∧
        ∀ v ∉ S, ∀ a : F, v.valuation F a ≤ 1 → v.valuation F (P.eval a) < 1 →
          (∀ y : F, v.valuation F y < 1 → v.valuation F y ≤ v.valuation F (P.eval a)) →
            w632935 v β (f.apply^[i] ![a, 1])

def w538452 : Prop :=
  ∀ G G', Lift G G' → w276216 → w032136 → w223863 G → w878810 G →
    w820417 G → w995485 G → w483904 G'

def w121078 (F : Type) [Field F] [NumberField F] (G : ℕ → ℕ) (g₀ : ℕ) : Prop :=
  ∀ (g : ℕ) (P : Polynomial F), g₀ ≤ g → w499515 g P → P.Separable → ∀ x : F,
    P.eval x ≠ 0 → ((P.natDegree : ℝ) - 3) * ht x ≤ w576438 P x + G g ∧
      ((P.natDegree : ℝ) - 6) * ht x ≤ w137493 P x + G g

def w129079 : Prop :=
  ∀ G G', Lift G G' → w124789 → ∀ (F : Type) [Field F] [NumberField F] (g₀ : ℕ),
    w682805 F G g₀ → w121078 F G' g₀

def w691722 : Prop :=
  ∀ G G', Lift G G' → w133961 → w943430 → w984758 → w934553 G →
    w040307 G → ∀ (g : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g →
      w121078 F G g → w927215 F g (G' g)

def w465275 : Prop :=
  ∀ G G', Lift G G' → w133961 → w943430 → w494692 → w101216 →
    w934553 G → w040307 G → w483904 G →
      ∀ (g : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g →
        w121078 F G g → w509006 F g (G' g)

def w229989 : Prop :=
  ∀ B, w379277 → w574150 ℚ B → w738388 B

end w387988.w206840
