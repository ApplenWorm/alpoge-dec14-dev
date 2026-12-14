import P.M83433
import P.M41329
import P.M30169

section

noncomputable section
namespace w439130.V.w704960.w018697
open NumberField MvPolynomial TrivSqZeroExt w439130.V.w618655
open Fintype (card)

def v716576 {d : ℕ} {A : Type} [CommRing A] (z : Fin d → A) (i : Fin d) : A :=
  (∏ a, (Polynomial.X - Polynomial.C (z a))).coeff i

def w117464 {d : ℕ} {A : Type} [CommRing A] (z β : Fin d → A) (i : Fin d) : A :=
  (-∑ b, Polynomial.C (β b) * ∏ a ∈ Finset.univ.erase b, (Polynomial.X - Polynomial.C (z a))).coeff i

def v757872 {ι A : Type} [CommRing A] (y v : ι → A) (i : ι) : DualNumber A := inl (y i) + inr (v i)

structure w733139 {F : Type} [Field F] (w : AbsoluteValue F ℝ) (B : ℕ) (θ : ℝ) : Prop where
  pos : 0 < θ
  le_one : θ ≤ 1
  sum : ∀ (ι : Type) (s : Finset ι) (a : ι → F) (x : ℝ), s.card ≤ B → 0 ≤ x → (∀ i ∈ s, w (a i) ≤ x) →
    θ * w (∑ i ∈ s, a i) ≤ x
  nat : ∀ n : ℕ, 0 < n → n ≤ B → θ ≤ w n

def w408749 : Prop := ∀ B : ℕ, 0 < B → w733139 (NormedField.toAbsoluteValue ℂ) B (1 / B) ∧
  ∀ (F : Type) [Field F] [CharZero F] (w : AbsoluteValue F ℝ), IsNonarchimedean w → w733139 w B (w B.factorial)

def w428606 : Prop := ∀ (g d : ℕ) (τ : Type) (u : Fin d → τ) (H : MvPolynomial (Option τ) ℤ), v992012 g H →
  ∃ R : MvPolynomial τ ℤ, v992012 ((2 * (d + g) + 1) ^ 2) R ∧ ∀ (A : Type) [CommRing A] (z : Fin d → A) (y : τ → A),
    y ∘ u = v716576 z → aeval y R = ∏ a, aeval (fun o : Option τ => o.elim (z a) y) H

def w030591 : Prop := ∀ (A : Type) [CommRing A],
  (∀ (ι : Type) [Fintype ι] (y v : ι → A) (f : MvPolynomial ι ℤ),
    aeval (v757872 y v) f = inl (aeval y f) + inr (w578634 y v f)) ∧
  ∀ (d : ℕ) (z β : Fin d → A), v716576 (v757872 z β) = v757872 (v716576 z) (w117464 z β)

def w365567 : Prop := ∀ (F S σ : Type) [Field F] [Fintype S] [DecidableEq S] [Fintype σ] (w : AbsoluteValue F ℝ)
  (B : ℕ) (θ Λ : ℝ) (a b : S → σ → F) (T : σ → F) (M : S → ℝ) (s₀ : S), w733139 w B θ → card σ ^ card S ≤ B → 0 ≤ Λ →
  (∀ s, 0 ≤ M s) → (∀ α, w ((∏ s, ∑ p, C (v757872 (a s) (b s) p) * X p).coeff α).snd ≤
    Λ * w ((∏ s, ∑ p, C (v757872 (a s) (b s) p) * X p).coeff α).fst) →
  (∀ s p, w (a s p * T p) ≤ M s) → ∑ p, a s₀ p * T p = 0 →
    θ ^ 2 * (w (∑ p, b s₀ p * T p) * ∏ s ∈ Finset.univ.erase s₀, w (∑ p, a s p * T p)) ≤ Λ * ∏ s, M s

def v692762 : Prop := ∀ (F : Type) [Field F] (w : AbsoluteValue F ℝ) (B d : ℕ) (θ : ℝ) (z : Fin d → F)
  (s : Fin d → Fin d), w733139 w B θ → d.factorial + 2 ≤ B → Function.Injective z → s ≠ id →
    ∃ a b, θ ^ (d.factorial + 3) ≤ w ((z a - z b)⁻¹ * (z (s a) - z (s b) - (z a - z b)))

def w569149 : Prop := ∀ (F S P : Type) [Field F] [Fintype S] [Fintype P] (w : AbsoluteValue F ℝ) (B : ℕ) (θ : ℝ)
  (c : S → P → F), w733139 w B θ → card S + 2 ≤ B →
    ∃ t : P → ℕ, (∀ p, t p ≤ card S ^ 2) ∧ ∀ s p, θ ^ (3 * card S) * w (c s p) ≤ w (∑ r, t r * c s r)

def w958969 : Prop := ∀ (F : Type) [Field F] (w : AbsoluteValue F ℝ) (d : ℕ) (q : ℝ) (z β : Fin d → F),
  IsNonarchimedean w → 1 < q → (∀ n : ℕ, 0 < n → n ≤ d → w n = 1) → (∀ a, w (z a) ≤ 1) →
  (∀ i, w (w117464 z β i) ≤ 1) → (∀ a b, w (β a - β b) ≤ q * w (z a - z b)) → ∀ a, w (β a) < q

def w670042 : Prop := ∀ (d : ℕ) (P : Polynomial ℚ) (v : Fin d → ℚ), P.Separable → ∃ R : Polynomial ℚ,
  ∀ (F : Type) [Field F] [CharZero F] (z : Fin d → F),
    P.map (algebraMap ℚ F) = ∏ a, (Polynomial.X - Polynomial.C (z a)) →
      (w117464 z fun a => Polynomial.aeval (z a) R) = fun i => (v i : F)

def w572647 : Prop := ∀ (x : ℂ) (d : ℕ), IsIntegral ℚ x → (minpoly ℚ x).natDegree = d →
  ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : F →+* ℂ) (z : Fin d → F), Function.Injective z ∧
    (minpoly ℚ x).map (algebraMap ℚ F) = ∏ a, (Polynomial.X - Polynomial.C (z a))

variable (G : ℕ → ℕ)

def w627912 : Prop := ∀ (g d k : ℕ) (τ : Type) (u : Fin d → τ) (H : MvPolynomial (Fin k ⊕ τ) ℤ), d + k ≤ g →
  v992012 g H → ∃ R : MvPolynomial τ ℤ, v992012 (G g) R ∧ ∀ (A : Type) [CommRing A] (z : Fin d → A) (y : τ → A),
    y ∘ u = v716576 z → aeval y R = ∏ s : Fin k → Fin d, aeval (Sum.elim (z ∘ s) y) H

def w036196 : Prop := ∀ (g d : ℕ) (σ : Type) [Fintype σ] (x : σ → MvPolynomial (Fin d) ℤ), d + card σ ≤ g →
  (∀ p, v992012 g (x p)) → ∃ f : (σ →₀ ℕ) → MvPolynomial (Fin d) ℤ, (∀ α, v992012 (G g) (f α)) ∧
    ∀ (A : Type) [CommRing A] (z : Fin d → A) (α : σ →₀ ℕ),
      aeval (v716576 z) (f α) = (∏ s : Fin d → Fin d, ∑ p, C (aeval (z ∘ s) (x p)) * X p).coeff α

def w754540 : Prop := ∀ (g d : ℕ) (F : Type) [Field F] (w : AbsoluteValue F ℝ) (θ Λ : ℝ) (z β : Fin d → F)
  (x : MvPolynomial (Fin d) ℤ) (r : F), d ≤ g → v992012 g x → w733139 w (G g) θ → Function.Injective z → 0 ≤ Λ →
  (∀ f, v992012 (G g) f → w (w578634 (v716576 z) (w117464 z β) f) ≤ Λ * w (aeval (v716576 z) f)) →
    w (r * aeval z x) ≤ 1 → θ ^ G g * w (r * w578634 z β x) ≤ Λ

def w299233 : Prop := ∀ (g d m : ℕ) (F : Type) [Field F] [NumberField F] (τ : F →+* ℂ) (z : Fin d → F)
  (R : Polynomial ℚ) (e v : Fin d → ℚ) (a : Fin d), d ≤ g → Function.Injective z → (∀ b, IsIntegral ℤ (z b)) →
  w403962.w290609.w795069 m (τ (z a)) → (v716576 z = fun i => (e i : F)) →
  ((w117464 z fun b => Polynomial.aeval (z b) R) = fun i => (v i : F)) →
  (∀ f, v992012 (G g) f → w385166 (m * (G g).factorial) e v f) →
    IsIntegral ℤ (((G g).factorial : F) * Polynomial.aeval (z a) R)

def w982271 : Prop := w450958 → w428606
def w680307 : Prop := w450958 → w428606 → ∀ G G', v383889 1 G G' → w627912 G'
def w442648 : Prop := w450958 → ∀ G G', Lift G G' → w627912 G → w036196 G'
def w409573 : Prop := w450958 → w030591 → w365567 → v692762 → w569149 → ∀ G G', Lift G G' →
  w036196 G → w754540 G'
def w055098 : Prop := w450958 → w403962.w322274.v879065.w735649 → w403962.w290609.w709521 → w408749 → w958969 →
  ∀ G G', Lift G G' → w754540 G → w299233 G'
def w533547 : Prop := w450958 → w408749 → w670042 → w572647 → ∀ G G', Lift G G' →
  w754540 G → w299233 G → w830537 G'

structure w836271 : Prop where
  w050328 : w408749
  roots : w982271
  dual : w030591
  product : w365567
  separation : v692762
  vector : w569149
  strict : w958969
  w117464 : w670042
  split : w572647
  maps : w680307
  w407061 : w442648
  speed : w409573
  integral : w055098
  w199536 : w533547

end w439130.V.w704960.w018697
