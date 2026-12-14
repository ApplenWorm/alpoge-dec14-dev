module
public import P.M81242

@[expose] public section

noncomputable section
namespace w439130.V.w121505
open MvPolynomial w439130.V.w618655 w439130.V.w564828
open w439130.w966260.w930355 (v721114)
open Fintype (card)

def w931334 : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (a X L : ℕ),
  (∀ X' L' f, 1 ≤ X → X ≤ X' → L ≤ L' → 𝒢.w799124 X L f → 𝒢.w799124 X' L' f) ∧
  (2 ≤ X → 𝒢.v810589 X L 𝒢.D ∧ ∀ i, 𝒢.w799124 X L (𝒢.T i)) ∧
  (∀ d : Derivation ℚ 𝒢.K 𝒢.K, d = ∑ i, d (𝒢.T i) • 𝒢.D i) ∧
  (∀ (ι : Type) [Fintype ι] (y : ι → 𝒢.K) (P : MvPolynomial ι ℤ), 𝒢.s ≤ a → a ≤ L →
    2 ≤ X → card ι ≤ 2 ^ a → (∀ l, 𝒢.w799124 X L (y l)) → v721114 X (size L) P →
      𝒢.w799124 X (L + w353121 a 1) (aeval y P)) ∧
  (∀ f, 𝒢.w131981 a X L 0 → 𝒢.w799124 X L f →
    (f ≠ 0 → 𝒢.z.val f ≠ 0) ∧ 𝒢.w799124 X (L + w353121 a 1) f⁻¹) ∧
  (∀ f (v : Derivation ℚ 𝒢.K 𝒢.K), 𝒢.w131981 a X L 2 → 𝒢.w799124 X L f →
    (∀ i, 𝒢.w799124 X L (v (𝒢.T i))) → 𝒢.w799124 X (L + w353121 a 2) (v f)) ∧
  ∀ L' J, 𝒢.w262278 a X L L' J → ((2 ^ size L' : ℕ) * Real.log X ≤ J) ∧
    ∀ a₁ L₁ L₁', 𝒢.s ≤ a₁ → a₁ ≤ L₁ → 0 < L₁ → (L₁' ≤ L' → 𝒢.w262278 a₁ X L₁ L₁' J) ∧
      (∀ k, L₁ + w353121 a₁ k ≤ L' → 𝒢.w131981 a₁ X L₁ k) ∧
      ∀ k, L₁ + w353121 a₁ k < L' → 𝒢.w131981 a₁ (X ^ 2 ^ size L₁) L₁ k

def w592303 : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (X L X' L' : ℕ) (f : 𝒢.K),
  1 ≤ X → X ≤ X' → L ≤ L' → 𝒢.w799124 X L f → 𝒢.w799124 X' L' f

def w406697 : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (X L : ℕ), 2 ≤ X →
  𝒢.v810589 X L 𝒢.D ∧ ∀ i, 𝒢.w799124 X L (𝒢.T i)

def w120367 : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F)
  (d : Derivation ℚ 𝒢.K 𝒢.K), d = ∑ i, d (𝒢.T i) • 𝒢.D i

def w207922 : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (a X L : ℕ) (ι : Type)
  [Fintype ι] (y : ι → 𝒢.K) (P : MvPolynomial ι ℤ), 𝒢.s ≤ a → a ≤ L → 2 ≤ X →
    card ι ≤ 2 ^ a → (∀ l, 𝒢.w799124 X L (y l)) → v721114 X (size L) P →
      𝒢.w799124 X (L + w353121 a 1) (aeval y P)

def w141808 : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (a X L : ℕ) (f : 𝒢.K),
  𝒢.w131981 a X L 0 → 𝒢.w799124 X L f → f ≠ 0 → 𝒢.z.val f ≠ 0

def w763675 : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (X L : ℕ) (f : 𝒢.K), 1 ≤ X →
  𝒢.w799124 X L f → (f ≠ 0 → 𝒢.z.val f ≠ 0) → 𝒢.w799124 X (L + 1) f⁻¹

def w235869 : Prop := ∀ (X L s : ℕ) (K : Type) [Field K] [CharZero K] (T : Fin s → K)
  (f : K), AlgebraicIndependent ℚ T → 2 ≤ X → v686540 X L T f →
    ∃ Q : MvPolynomial (Option (Fin s)) ℤ, v721114 X (size (L + 1)) Q ∧
      (∀ o, v721114 X (size (L + 1)) (pderiv o Q)) ∧
      aeval (fun o : Option (Fin s) ↦ o.elim f T) Q = 0 ∧
      aeval (fun o : Option (Fin s) ↦ o.elim f T) (pderiv none Q) ≠ 0

def w564091 : Prop := ∀ (K : Type) [Field K] [CharZero K] (σ : Type) [Fintype σ]
  (y : σ → K) (f : K) (Q : MvPolynomial (Option σ) ℤ) (d : Derivation ℚ K K),
  aeval (fun o : Option σ ↦ o.elim f y) Q = 0 →
    d f * aeval (fun o : Option σ ↦ o.elim f y) (pderiv none Q) =
      -∑ i, d (y i) * aeval (fun o : Option σ ↦ o.elim f y) (pderiv (some i) Q)

def w610350 : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (a X L : ℕ) (f : 𝒢.K)
  (v : Derivation ℚ 𝒢.K 𝒢.K), 𝒢.w131981 a X L 2 → 𝒢.w799124 X L f →
    (∀ i, 𝒢.w799124 X L (v (𝒢.T i))) → 𝒢.w799124 X (L + w353121 a 2) (v f)

def w235896 : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (a X L L' : ℕ) (J : ℝ),
  𝒢.w262278 a X L L' J → ((2 ^ size L' : ℕ) * Real.log X ≤ J) ∧
    ∀ a₁ L₁ L₁', 𝒢.s ≤ a₁ → a₁ ≤ L₁ → 0 < L₁ → L₁' ≤ L' → 𝒢.w262278 a₁ X L₁ L₁' J

def w204123 : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (a X L L' : ℕ) (J : ℝ),
  𝒢.w262278 a X L L' J → ∀ a₁ L₁ k, 𝒢.s ≤ a₁ → a₁ ≤ L₁ →
    (L₁ + w353121 a₁ k ≤ L' → 𝒢.w131981 a₁ X L₁ k) ∧
    (L₁ + w353121 a₁ k < L' → 𝒢.w131981 a₁ (X ^ 2 ^ size L₁) L₁ k)

def w817898 : Prop := w395949 → w207922
def w744093 : Prop := w850248.w469660 → w120367
def w555364 : Prop := w592303 → w406697 → w120367 →
  w207922 → w141808 → w763675 → w235869 → w564091 → w610350
def w101288 : Prop := w850248.w469660 → w395949 → w931334

end w439130.V.w121505
