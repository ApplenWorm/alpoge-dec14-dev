module
public import P.M25699
public import P.M59555

@[expose] public section

noncomputable section
namespace w439130.w966260.w930355
open w439130.w966260.Core NumberField IsDedekindDomain

def w520028 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (w : w682678 L) (q : ℕ), Over w q → Nat.card (L ≃ₐ[ℚ] L) < q →
    ∃ γ, w081247 w γ

def w173050 : Prop :=
  ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F] (σ : F →ₐ[ℚ] L) (w : w682678 L)
    (P : w682678 F) (q : ℕ) (γ : L ≃ₐ[ℚ] L), Over w q → w081247 w γ →
    (∀ y : F, P.valuation F y < 1 ↔ w.valuation L (σ y) < 1) → ∀ y : F, (γ ^ (v121985 P (q : F)).toNat) (σ y) = σ y

def w736334 : Prop :=
  w738162.w864755 → ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] {d s : ℕ} (ζ : L) (x : Fin d → L)
    (g : Fin d → Fin s → L) (A : Fin s → Fin d) (w : w682678 L) (q : ℕ) (γ : L ≃ₐ[ℚ] L) (π : Equiv.Perm (Fin d))
    (e : Fin d → ℕ), w597018 ζ x g → Over w q → d < q → w081247 w γ → w140551 ζ x γ π →
    (∀ i, 0 < e i ∧ (γ ^ e i) (x i) = x i) → (Matrix.of fun a => g (A a)).det ≠ 0 →
    ∃ H : Fin s → v719381 d, (∀ a, (H a).perm = π ∧ (H a).w225876) ∧ v882934 ζ x g H ≠ 0 ∧
      ∑ a, (w173320 (w628036 w q) (x (A a)) -
          if w.valuation L (x (A a)) = 1 ∧ w.valuation L (1 - x (A a)) = 1 then 1 - 1 / (e (A a) : ℝ) else 1)
        ≤ w628036 w q (Matrix.of fun a => g (A a)).det - w628036 w q (v882934 ζ x g H) - w401505 ζ x w H

def w079235 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] {d s : ℕ} (ζ : L) (x : Fin d → L) (g : Fin d → Fin s → L)
    (A : Fin s → Fin d) (w085426 : AbsoluteValue L ℝ), (∀ i, x i ≠ 0 ∧ x i ≠ 1) → (Matrix.of fun a => g (A a)).det ≠ 0 →
    ∃ H : Fin s → v719381 d, (∀ a, (H a).perm = 1 ∧ (H a).w225876) ∧ v882934 ζ x g H ≠ 0 ∧
      ∑ a, w173320 (fun y => -Real.log (w085426 y)) (x (A a)) - s * (Real.log 2 - Real.log (w085426 ((d.factorial : ℕ) : L)))
        ≤ -Real.log (w085426 (Matrix.of fun a => g (A a)).det) + Real.log (w085426 (v882934 ζ x g H))

def w039379 {L : Type} [Field L] [NumberField L] (w : Nat.Primes → w682678 L) (τ : L →+* ℂ) (φ : ℝ → ℝ) (y : L) : ℝ :=
  ((∑ᶠ q : Nat.Primes, ∑ᶠ g : L ≃ₐ[ℚ] L, φ (w628036 (w q) q (g y)) * Real.log q) +
    ∑ᶠ g : L ≃ₐ[ℚ] L, φ (-Real.log ‖τ (g y)‖)) / Nat.card (L ≃ₐ[ℚ] L)

def w914026 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (w : Nat.Primes → w682678 L) (τ : L →+* ℂ) (y : L),
    (∀ q : Nat.Primes, Over (w q) q) → y ≠ 0 → w039379 w τ id y = 0

def w249676 : Prop :=
  ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F] (σ : F →ₐ[ℚ] L) (w : w682678 L)
    (q : ℕ) (P : w682678 F), Over w q → ((q : 𝓞 F) ∈ P.asIdeal) →
    (Nat.card {g : L ≃ₐ[ℚ] L // ∀ y : F, P.valuation F y < 1 ↔ w.valuation L (g (σ y)) < 1} : ℝ) *
        Module.finrank ℚ F * Real.log q =
      Nat.card (L ≃ₐ[ℚ] L) * (v121985 P (q : F) : ℝ) * Real.log (Ideal.absNorm P.asIdeal)

def w384596 : Prop :=
  w249676 → ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F] (σ : F →ₐ[ℚ] L)
    (w : Nat.Primes → w682678 L) (τ : L →+* ℂ) (x : F),
    (∀ q : Nat.Primes, Over (w q) q) → x ≠ 0 → w351061.ht x ≤ w039379 w τ (fun v => max v 0) (σ x)

def w193275 : Prop :=
  w249676 → ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F] (σ : F →ₐ[ℚ] L)
    (w : Nat.Primes → w682678 L) (x : F) (P : Nat.Primes → (L ≃ₐ[ℚ] L) → w682678 F) (S : Finset Nat.Primes),
    (∀ q : Nat.Primes, Over (w q) q) → x ≠ 0 → x ≠ 1 →
    (∀ q g y, (P q g).valuation F y < 1 ↔ (w q).valuation L (g (σ y)) < 1) →
    (∑ q ∈ S, ∑ᶠ g : L ≃ₐ[ℚ] L, (if (P q g).valuation F x = 1 ∧ (P q g).valuation F (x - 1) = 1 then 1 - 1 / (v121985 (P q g) ((q : ℕ) : F) : ℝ)
        else 1) * Real.log q) / Nat.card (L ≃ₐ[ℚ] L) ≤
      w351061.w647290 x + Real.log |(discr F : ℝ)| / Module.finrank ℚ F

def w685062 : Prop :=
  w520028 → w738162.w864755 → w173050 → w736334 → w079235 → w914026 → w249676 → w384596 →
    w193275 → w551459

def w767042 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : w682678 L) (γ : L ≃ₐ[ℚ] L), w827422 w γ → ∀ y, w.valuation L (γ y) = w.valuation L y

def w887333 {d : ℕ} (π : Equiv.Perm (Fin d)) (u : Fin 3) (i : Fin d) (k : Fin d.factorial) : v719381 d :=
  ⟨π, u, i, k, false⟩

def w479988 : Prop :=
  ∀ (L : Type) [Field L] {d s : ℕ} (ζ : L) (x : Fin d → L) (g : Fin d → Fin s → L) (π : Equiv.Perm (Fin d))
    (u : Fin 3) (i : Fin d), IsPrimitiveRoot ζ d.factorial →
    ∑ k, (w887333 π u i k).v929462 ζ x = (d.factorial : L) * w228258 u (x i) ∧
    ∑ k, (w887333 π u i k).w466165 ζ x g = (d.factorial : L) • (w172581 u (x i) • g i)

def w419553 : Prop :=
  w738162.w864755 → ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] {d : ℕ} (ζ : L) (x : Fin d → L)
    (w : w682678 L) (q : ℕ) (γ : L ≃ₐ[ℚ] L) (π : Equiv.Perm (Fin d)) (u : Fin 3) (i : Fin d) (k : Fin d.factorial) (e : ℕ),
    IsPrimitiveRoot ζ d.factorial → w140551 ζ x γ π →
    ζ ^ (k : ℕ) * γ ((w887333 π u i k).v929462 ζ x) = (w887333 π u i k).v929462 ζ x ∧
    (Over w q → d < q → w081247 w γ → (k : ℕ) ≠ 0 → 0 < e → (∀ j, (γ ^ e) (x ((π ^ j) i)) = x ((π ^ j) i)) →
      (∀ j, w.valuation L (w228258 u (x ((π ^ j) i))) ≤ 1) → (w887333 π u i k).v929462 ζ x ≠ 0 →
      1 / (e : ℝ) ≤ w628036 w q ((w887333 π u i k).v929462 ζ x))

def w126844 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : w682678 L) {s : ℕ} {ι : Type} [Fintype ι] (u : Fin s → ι → Fin s → L),
    (Matrix.of fun a => ∑ k, u a k).det ≠ 0 → ∃ κ : Fin s → ι, (Matrix.of fun a => u a (κ a)).det ≠ 0 ∧
      w.valuation L (Matrix.of fun a => ∑ k, u a k).det ≤ w.valuation L (Matrix.of fun a => u a (κ a)).det

def w279785 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : w682678 L) (q : ℕ) (y : L), y ≠ 0 → y ≠ 1 → Over w q →
    ∃ u : Fin 3, w.valuation L (w228258 u y) ≤ 1 ∧
      w173320 (w628036 w q) y = w628036 w q (w228258 u y) - w628036 w q (w172581 u y) ∧
      (w.valuation L y = 1 ∧ w.valuation L (1 - y) = 1 → w628036 w q (w228258 u y) = 0)

def w685483 : Prop := w767042 → w479988 → w419553 → w126844 → w279785 → w736334

end w439130.w966260.w930355
