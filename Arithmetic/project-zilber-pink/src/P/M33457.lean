import P.M21856
import P.M41451
import P.M76433
import P.M46262

set_option autoImplicit false
noncomputable section
namespace w581521.Z
open Matrix MvPolynomial Filter Topology Metric
open w810138.F (w340002 w071643)
open w228282 (Over w978083)
open w228282.w642562 (w334845 w958879)
variable {s : ℕ} {κ : Type}

abbrev w779472 (s : ℕ) := Fin s → ℂ
def w080424 (A : w779472 s → Fin s → w779472 s) : List (Fin s) → (w779472 s → ℂ) → w779472 s → ℂ
  | [], f => f
  | a :: l, f => fun p => fderiv ℂ (w080424 A l f) p (A p a)
def v579169 (A : w779472 s → Fin s → w779472 s) (i : ℕ) (f : w779472 s → ℂ) (p : w779472 s) (x : ℝ) : Prop := ∀ l : List (Fin s), l.length ≤ i → ‖w080424 A l f p‖ ≤ x
abbrev v327689 (s i : ℕ) := {ν : Fin s → Fin (i + 1) // ∑ a, (ν a : ℕ) ≤ i}
def v333374 {i : ℕ} (ν : v327689 s i) : List (Fin s) := (List.finRange s).flatMap fun a => List.replicate (ν.1 a) a
def v778588 {i : ℕ} (A : w779472 s → Fin s → w779472 s) (f : v327689 s i → w779472 s → ℂ) (p : w779472 s) : ℂ := (of fun ν μ => w080424 A (v333374 ν) (f μ) p).det
def w739279 (s : ℕ) : w779472 s → Fin s → w779472 s := fun _ a => Pi.single a 1
abbrev w249891 (η : κ → ℂ) : Set (κ → ℂ) := zeroLocus ℂ (w071643 w340002 η)
def w328365 (η : κ → ℂ) (I : Fin s → κ) : Prop :=
  AlgebraicIndependent ℚ (η ∘ I) ∧ ∀ j, IsAlgebraic (Algebra.adjoin ℚ (Set.range (η ∘ I))) (η j)
variable [Fintype κ]
def w380327 (η : κ → ℂ) (I : Fin s → κ) (β : w779472 s → κ → ℂ) (w : w779472 s) : Prop :=
  AnalyticAt ℂ β w ∧ ∀ᶠ w' in 𝓝 w, β w' ∈ w249891 η ∧ β w' ∘ I = w'
def w242878 {ι : Type} (η : κ → ℂ) (I : Fin s → κ) (J : ι → κ) : Prop :=
  ∃ (h : MvPolynomial κ ℂ) (Ξ : (w779472 s → κ → ℂ) → w779472 s → ℂ) (m i e : ℕ) (C : ℝ), eval η h ≠ 0 ∧
    (∀ β w, w380327 η I β w → eval (β w) h ≠ 0 → (∀ β', β =ᶠ[𝓝 w] β' → Ξ β' w = Ξ β w) ∧ AnalyticAt ℂ (Ξ β) w ∧
      ∀ A (x : ℝ), AnalyticAt ℂ A w → 1 ≤ x → (∀ j, ‖β w j‖ ≤ 1 → v579169 A i (fun w => β w j) w x) →
        ∀ c, ‖(of (A w)).det ^ m * Ξ β w * β w (J c)‖ ≤ C * x ^ e) ∧
    ∀ β, w380327 η I β (η ∘ I) → β (η ∘ I) = η → Ξ β (η ∘ I) ≠ 0

def w229598 : Prop := ∀ s i, ∃ m : ℕ, ∀ (A : w779472 s → Fin s → w779472 s) (h : w779472 s → ℂ) (f : v327689 s i → w779472 s → ℂ) p, AnalyticAt ℂ A p →
  AnalyticAt ℂ h p → (∀ μ, AnalyticAt ℂ (f μ) p) →
    v778588 A (fun μ w => h w * f μ w) p = (of (A p)).det ^ m * h p ^ Fintype.card (v327689 s i) * v778588 (w739279 s) f p
def w497418 : Prop := ∀ i N, ∃ c : ℕ, ∀ s (A : w779472 s → Fin s → w779472 s) p (z : w779472 s → w779472 N) (r B x : ℝ), AnalyticAt ℂ A p →
  AnalyticAt ℂ z p → 0 < r → r ≤ 1 → 1 ≤ B → 1 ≤ x →
  (∀ F : w779472 N → ℂ, AnalyticOnNhd ℂ F (ball (z p) r) → (∀ v ∈ ball (z p) r, ‖F v‖ ≤ B) →
    (∀ j, v579169 A i (fun w => z w j - z p j) p x) → v579169 A i (fun w => F (z w)) p ((2 * B * x / r) ^ c)) ∧
  ∀ U : w779472 N → w779472 N, AnalyticOnNhd ℂ U (ball (z p) r) → (∀ v ∈ ball (z p) r, ‖U v‖ ≤ B) → r ≤ ‖(fderiv ℂ U (z p)).det‖ →
    (∀ j, v579169 A i (fun w => U (z w) j) p x) → ∀ j, v579169 A i (fun w => z w j - z p j) p ((2 * B * x / r) ^ c)
def w023450 : Prop := ∀ s N ρ (e : Fin ρ → w779472 s → ℂ) (z : w779472 s → w779472 N) p, (∀ a, AnalyticAt ℂ (e a) p) → AnalyticAt ℂ z p →
  Function.Injective (fderiv ℂ z p) → (∀ c : Fin ρ → ℂ, (∀ᶠ w in 𝓝 p, ∑ a, c a * e a w = 0) → c = 0) →
  ∃ (i ρ' : ℕ) (σ : v327689 s i ≃ Fin ρ ⊕ Fin ρ') (P : Fin ρ' → MvPolynomial (Fin N) ℂ),
    v778588 (w739279 s) (fun μ => Sum.elim e (fun b w => eval (z w) (P b)) (σ μ)) p ≠ 0
def w283504 : Prop := ∀ s (κ : Type) [Fintype κ] (η : κ → ℂ) (I : Fin s → κ), w328365 η I → ∃ h, eval η h ≠ 0 ∧
  ∀ y ∈ w249891 η, eval y h ≠ 0 → ∃ β, w380327 η I β (y ∘ I) ∧ (∀ᶠ y' in 𝓝 y, y' ∈ w249891 η → y' = β (y' ∘ I)) ∧
    ∀ P, (∀ᶠ w in 𝓝 (y ∘ I), eval (β w) P = 0) → P ∈ w071643 w340002 η
def w521597 : Prop := ∀ (κ : Type) [Fintype κ] (P : Ideal (MvPolynomial κ ℂ)) h (f : (κ → ℂ) → ℂ) (N : ℕ) (C : ℝ), P.IsPrime →
  h ∉ P → (∀ y ∈ zeroLocus ℂ P, eval y h ≠ 0 → ‖f y‖ ≤ C * (1 + ‖y‖) ^ N ∧
    ∃ F, AnalyticAt ℂ F y ∧ ∀ᶠ y' in 𝓝 y, y' ∈ zeroLocus ℂ P → f y' = F y') →
  ∃ a b, b ∉ P ∧ ∀ y ∈ zeroLocus ℂ P, eval y b ≠ 0 → eval y h ≠ 0 ∧ f y = eval y a / eval y b
def w277387 : Prop := ∀ (κ : Type) [Fintype κ], (∀ (P : Ideal (MvPolynomial κ ℂ)) h, P.IsPrime → h ∉ P →
    zeroLocus ℂ P ⊆ closure {y ∈ zeroLocus ℂ P | eval y h ≠ 0}) ∧ ∀ E : Set (κ → ℂ), IsClosed E →
  (∀ e ∈ E, ∃ h, eval e h ≠ 0 ∧ ∀ z ∈ zeroLocus ℂ (vanishingIdeal ℂ E), eval z h ≠ 0 → z ∈ E) →
    zeroLocus ℂ (vanishingIdeal ℂ E) ⊆ E
def w431403 : Prop := ∀ (κ : Type) [Fintype κ] (η : κ → ℂ) P,
  (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ w340002, σ a = a) → eval (fun j => σ (η j)) P = 0) → P ∈ w071643 w340002 η
def w825476 : Prop := ∀ (κ ι : Type) [Fintype κ] [Fintype ι] (E : Set (κ → ℂ)) (f : ι → MvPolynomial κ ℤ),
  (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ w340002, σ a = a) → ∀ e ∈ E, (fun j => σ (e j)) ∈ E) →
  (∀ z ∈ zeroLocus ℂ (vanishingIdeal ℂ E), ∃ i, aeval z (f i) ≠ 0) → ∃ N : ℕ, 0 < N ∧ ∀ O : ValuationSubring ℂ,
    O.valuation (N : ℂ) = 1 → ∀ e ∈ E, (∀ j, e j ∈ O) → ∃ i, O.valuation (aeval e (f i)) = 1
def w757445 : Prop := ∀ (k : w228282.w642562.w870640) [NumberField k] (p : ℕ) (O : ValuationSubring ℂ) σ, p.Prime → O.valuation (p : ℂ) < 1 →
  w810138.w527224.w521768 O σ → (∃ a ∈ k, σ a ≠ a) → (p : ℤ) ∣ NumberField.discr k
def w063370 : Prop := ∀ (κ : Type) [Fintype κ] (P : Ideal (MvPolynomial κ ℂ)) a b (R : Set κ), P.IsPrime → b ∉ P →
  (∀ B : ℝ, ∃ C : ℝ, ∀ y ∈ zeroLocus ℂ P, eval y b ≠ 0 → (∀ j ∈ R, ‖y j‖ ≤ B) → ‖eval y a / eval y b‖ ≤ C) →
  ∃ Q : Polynomial (MvPolynomial R ℂ), Q.Monic ∧ ∀ y ∈ zeroLocus ℂ P, eval y b ≠ 0 →
    Q.eval₂ (eval fun j : R => y j) (eval y a / eval y b) = 0
def w164138 : Prop := ∀ (κ τ : Type) [Fintype κ] [Fintype τ] (η : κ → ℂ) a b (g : τ → MvPolynomial κ ℚ) (R : τ → Set κ),
  a ∉ w071643 w340002 η → b ∉ w071643 w340002 η → (∀ t, ∃ Q : Polynomial (MvPolynomial (R t) ℂ), Q.Monic ∧ ∀ y ∈ w249891 η, eval y b ≠ 0 →
    Q.eval₂ (eval fun j : R t => y j) (eval y a * aeval y (g t) / eval y b) = 0) →
  ∃ x ∈ Subfield.closure (Set.range η), x ≠ 0 ∧ ∃ r, 0 < r ∧ ∀ t, IsIntegral (Algebra.adjoin ℚ (η '' R t)) (x * aeval η (g t) ^ r)
def w993617 : Prop := ∀ (S : w334845) s (κ ι : Type) [Fintype κ] [Fintype ι] (ξ : κ → ∀ m, S.k m) (η : κ → ℂ) (I : Fin s → κ)
  (J : ι → κ), (∀ a, S.w656176 (ξ (I a)) ∈ S.v129527) → w978083 w340002 S.𝒰 (fun m j => (ξ j m : ℂ)) η → w328365 η I → (∃ c, η (J c) = 1) → w242878 η I J →
    ∀ ε > 0, ∀ᶠ m in (S.𝒰 : Filter ℕ), w958879 (fun c => (ξ (J c) m : ℂ)) ≤ ε * S.h m
def w346418 : Prop := w228282.w642562.w661951 → w228282.w642562.w383021 → w228282.w642562.v019152 → w810138.F.w047994 → w283504 → w521597 → w063370 → w164138 → w993617
def w884326 : Prop := ∀ (κ ι : Type) [Fintype κ] [Fintype ι] (f : ι → (κ → ℂ) → ℂ) (h : (κ → ℂ) → ℂ) p,
  (∀ i, AnalyticAt ℂ (f i) p) → AnalyticAt ℂ h p → (∀ᶠ x in 𝓝 p, (∀ i, f i x = 0) → h x = 0) →
    ∃ (N : ℕ) (C : ℝ), ∀ᶠ x in 𝓝 p, ‖h x‖ ^ N ≤ C * ∑ i, ‖f i x‖

end w581521.Z
