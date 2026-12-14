import P.M47063
import P.M38878
import P.M83699
import P.M71588

section

open scoped BigOperators
noncomputable section
namespace w439130.w906888.w735106
open w357961 w357961.w560388.w846893 MvPolynomial NumberField
open w439130.E.w735106 (w056039 w844196 w568198 w147868 w582906 w927159 w093005 w885182 w029735 w232697 w451514 w024830 w529005)

section
variable {ι κ : Type} {s : ℕ}

def w699046 (u : ℕ → ι) : ℕ → Unit → MvPolynomial ι ℤ := fun j _ => X (u j)

def w716883 (n k : ℕ) (τ : ι → ℝ) (u : ℕ → ι) : w056039 ι Unit s → ℝ := w232697 n k τ (w699046 u)

def w829441 (s : ℕ) (j : ℕ) : w056039 ι Unit s := w024830 s j ()

def w195741 {R : Type} [CommSemiring R] (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι R) :
    MvPolynomial (w056039 ι Unit s) R :=
  ∑ a ∈ U.support, monomial (Finsupp.mapDomain Sum.inl a + Finsupp.single (w568198 : w056039 ι Unit s)
      (E - Finsupp.weight w a))
    (U.coeff a)

def w126728 {R : Type} [CommRing R] (n k : ℕ) (τ : ι → ℝ) (E : κ → ℕ) (ρ : κ → MvPolynomial ι R)
    (u : ℕ → ι) :
    w844196 κ Unit s → MvPolynomial (w056039 ι Unit s) R
  | Sum.inl i => w195741 (w927159 n k τ) (E i) (ρ i)
  | Sum.inr ((j, f), a) => (![X (Sum.inl (u j)) - X (w147868 j f 0) * X (w147868 j f 1),
      X (w147868 j f 2) * X w568198 + X (w147868 j f 3) * X (w147868 j f 0) - 1] : Fin 2 →
          MvPolynomial (w056039 ι Unit s) R) a
end

section Field
variable {F : Type} [Field F] [NumberField F] {ι κ : Type} {s : ℕ}

def w986759 (q : ℕ) (x : 𝓞 F) : ℕ := Nat.log q ⌊house (x : F)⌋₊

def w744622 (s : ℕ) (z : ι → 𝓞 F) (u : ℕ → ι) (M : 𝓞 F) : 𝓞 F := M * ∏ j : Fin s, z (u j)

def w696057 (n k q : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (c : ℕ → 𝓞 F) : w056039 ι Unit s → 𝓞 F
  | Sum.inl l => z l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr ((j, _), a)) => (![z (u j), (q : 𝓞 F) ^ w986759 q (z (u j)),
      (q : 𝓞 F) ^ (w529005 n k q J + w986759 q (z (u j)) + 1) - c j * z (u j), c j] : Fin 4 → 𝓞 F) a

def w859413 (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) : w056039 ι Unit s → ℕ
  | Sum.inl l => w529005 n k q J * w927159 n k τ l
  | Sum.inr (Sum.inl _) => w529005 n k q J
  | Sum.inr (Sum.inr ((j, _), a)) => (![w986759 q (z (u j)), w529005 n k q J * w927159 n k τ (u j),
                                       w986759 q (z (u j)) + 1,
      w529005 n k q J + 1] : Fin 4 → ℕ) a

def w479713 (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι (𝓞 F)) (i : κ) : ℕ :=
  (ρ i).support.sup fun a => Finsupp.weight (w927159 n k τ) a
end Field

end w439130.w906888.w735106

end

end

section

open scoped BigOperators
noncomputable section
namespace w439130.w906888.w735106
open w357961 w357961.w560388.w846893 MvPolynomial NumberField
open w439130.v896959 (w168457)
open w439130.E.w735106 (w056039 w844196 w568198 w147868 w582906 w927159 w093005 w885182 w029735 w232697 w451514 w024830 w529005)

def v200100 (F : Type) [Field F] [NumberField F] : ℝ :=
  2 * (Module.finrank ℚ F : ℝ) ^ 2 * Real.exp (w836812 F)

def w620208 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a u : 𝓞 F), u ≠ 0 →
    ∃ c : 𝓞 F, ∀ w : InfinitePlace F, w ((a - c * u : 𝓞 F) : F) ≤ v200100 F * w (u : F)

def w118186 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι] (n s k : ℕ),
  Fintype.card ι ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), 0 < J →
    (∀ l, w168457 (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (w370835 (z (u j)) / J)) →
    M ≠ 0 → w370835 M ≤ k * J →
  (∀ l, 0 ≤ τ l) ∧ (∀ l, 0 ≤ w716883 (s := s) n k τ u l ∧ w716883 (s := s) n k τ u l ≤ 1 / 4) ∧
  (∀ j < s, g j ≤ w093005 k ∧ z (u j) ≠ 0 ∧ z (u j) ∣ w744622 s z u M ∧ w370835 (z (u j)) ≤ w885182 k * J / 4 ∧
    0 ≤ w451514 k γ j ∧ w451514 k γ j + 1 / (w093005 k : ℝ) ≤ g j * (w370835 (z (u j)) / (w885182 k * J)) ∧ γ j ≤
        (k : ℝ) ^ 2 / 4) ∧
  w744622 s z u M ≠ 0 ∧ w370835 (w744622 s z u M) ≤ w093005 k * (w885182 k * J)

def w316820 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ]
    (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (w993658 Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ)
    (c : ℕ → 𝓞 F), 0 < J → Q' + 1 ≤ w993658 → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ i, w837088 k w993658 J (ρ i) ∧ eval z (ρ i) = 0) → q.Prime →
  (∀ i : w844196 κ Unit s, w837088 (w093005 k) Q' (w885182 k * J) (w126728 n k τ (w479713 n k τ ρ) ρ u i) ∧
    aeval (fun l => (w696057 n k q J z u c l : F) / (q : F) ^ w859413 n k q J τ z u l)
        (w126728 n k τ (w479713 n k τ ρ) ρ u i) = 0) ∧
  ∀ j < s, w696057 n k q J z u c (w829441 (ι := ι) s j) = z (u j)

def w380016 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ]
    (n s k : ℕ)
  (τ : ι → ℝ) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (R : Type) [CommRing R] (σ : 𝓞 F →+* R),
  (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ i, (ρ i).totalDegree ≤ k) →
  (∀ i : w844196 κ Unit s, MvPolynomial.map σ (w126728 n k τ (w479713 n k τ ρ) ρ u i) =
      w126728 n k τ (w479713 n k τ ρ) (fun i => MvPolynomial.map σ (ρ i)) u i) ∧
  ∀ i, (MvPolynomial.map σ (ρ i)).totalDegree ≤ k ∧
    (∀ a ∈ (MvPolynomial.map σ (ρ i)).support, Finsupp.weight (w927159 n k τ) a ≤ w479713 n k τ ρ i) ∧
    w479713 n k τ ρ i ≤ (n + 1) * k ^ 3

end w439130.w906888.w735106

end

end

section

open scoped BigOperators
noncomputable section
namespace w439130.w906888.w735106
open w357961 w357961.w560388.w846893 MvPolynomial
open w439130.E.w735106 (w056039 w844196 w568198 w147868 w582906 w927159 w093005 w885182 w029735 w232697 w451514 w024830 w529005)

def w158038 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (τ : ι → ℝ) (γ : ℕ → ℝ) (u : ℕ → ι) (g : ℕ → ℕ) (p : ℕ) [Fact p.Prime]
      (ρ : κ → MvPolynomial ι (v608917 p))
    (E : κ → ℕ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
        (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j ≤ (k : ℝ) ^ 2 / 4) →
    (∀ i, (ρ i).totalDegree ≤ k ∧ (∀ a ∈ (ρ i).support, Finsupp.weight (w927159 n k τ) a ≤ E i) ∧
      E i ≤ (n + 1) * k ^ 3) →
  ∀ (m : v608917 p) (z' : w056039 ι Unit s → v608917 p), m * z' w568198 = 1 →
    w546075 p n s (w093005 k) z' (w126728 n k τ E ρ u) (w829441 s) g (w716883 n k τ u) (w451514 k γ) →
    w546075 p n s k (fun l => m ^ w927159 n k τ l * z' (Sum.inl l)) ρ u g τ γ

def w644991 : Prop := ∀ (p : ℕ) [Fact p.Prime] (q : ℕ), q.Coprime p → IsUnit ((q : ℕ) : v608917 p)

end w439130.w906888.w735106

end

end

section

open scoped BigOperators
noncomputable section
namespace w439130.w906888.w735106
open w357961 w357961.w560388.w846893 MvPolynomial NumberField
open w439130.v896959 (w168457)
open w439130.E.w735106 (w056039 w844196 w568198 w147868 w582906 w927159 w093005 w885182 w029735 w232697 w451514 w024830 w529005)

theorem w150241 (h : w407550) : w620208 :=
  fun F _ _ a u hu => h F a u hu

end w439130.w906888.w735106

end

end
