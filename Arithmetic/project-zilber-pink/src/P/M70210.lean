module
public import P.M69152

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w439130.w000119
open w357961 w357961.w560388.w846893 MvPolynomial NumberField w439130.v896959

def w265872 (q t : ℕ) : ℕ := 6 * q * (t + 1)
def w246861 (s q t : ℕ) : ℕ := 6 * (t + 1) * (q + 1) * (s + 1)
def w160667 (s m κ d q t : ℕ) : ℕ := w336478 d q (w265872 q t) s (w246861 s q t) m κ
def v088870 (cF : ℕ → ℕ → ℕ → ℕ) (s m d q t J₀ Q : ℕ) : ℕ :=
  (3 * w701306 q s (w246861 s q t) m + 8 * d + 2 * Q + 1) * cF d q (w265872 q t) + J₀ + Q + 1

def w726179 (q r : ℕ) (h o A J : ℝ) (w : w667447 r → ℝ) (x : w667447 r) : ℝ :=
  if x = w667447.w136368 ∨ x = w667447.v198511 then (h + o) / J
  else if x = w667447.beta then (q * h - A + o) / (r * J)
  else if x = w667447.v537254 then (A + o) / J else w x

def w618599 (d q m : ℕ) (h : ℝ) : ℝ := 10 * d * (2 * w182598 q m + 9 * d * q) * h

def w699090 : Prop :=
  ∀ (d q t s m κ : ℕ) (h o A N : ℝ) (w : w667447 (w265872 q t) → ℝ), 1 ≤ d → 3 ≤ q → 0 < h → 0 ≤ o →
    (3 * w701306 q s (w246861 s q t) m + 8 * d) * o ≤ h → 0 ≤ A → A ≤ q * h + o → N ≤ (q - 2 - 1 / (t + 1 : ℝ)) * h →
    0 ≤ w911179 d q (w265872 q t) s (w246861 s q t) m κ (w726179 q (w265872 q t) h o A (w618599 d q m h) w) 0 ∧
    w911179 d q (w265872 q t) s (w246861 s q t) m κ (w726179 q (w265872 q t) h o A (w618599 d q m h) w) 0 +
        1 / (w160667 s m κ d q t : ℝ) ≤
      w798814 s (w246861 s q t) m *
        (d * (w182598 q m * (h - o) + (1 - 2 / (w265872 q t : ℝ)) * A - N - o) / w618599 d q m h)

def w876514 : Prop :=
  ∀ (d q t s m κ : ℕ) (h o A : ℝ) (w : w667447 (w265872 q t) → ℝ), 1 ≤ d → 3 ≤ q → 0 < h → 0 ≤ o → 8 * d * o ≤ h →
    0 ≤ A → A ≤ q * h + o → ∀ j, 1 ≤ j → j ≤ d →
      0 ≤ w911179 d q (w265872 q t) s (w246861 s q t) m κ (w726179 q (w265872 q t) h o A (w618599 d q m h) w) j ∧
      w911179 d q (w265872 q t) s (w246861 s q t) m κ (w726179 q (w265872 q t) h o A (w618599 d q m h) w) j +
          1 / (w160667 s m κ d q t : ℝ) ≤
        w318563 d q s (w246861 s q t) m κ j * (d * (h - o) / w618599 d q m h)

def w592813 : Prop :=
  ∀ s m κ d q t : ℕ, 1 ≤ d → 3 ≤ q →
    (∀ j ≤ d, w318563 d q s (w246861 s q t) m κ j ≤ w160667 s m κ d q t) ∧
    Fintype.card (w667447 (w265872 q t)) ≤ w160667 s m κ d q t ∧ 5 ≤ w160667 s m κ d q t ∧ d + 1 ≤ w160667 s m κ d q t ∧
    m + 1 ≤ w160667 s m κ d q t ∧ q + (w265872 q t) ^ 4 + w182598 q m + 1 ≤ w160667 s m κ d q t ∧
    2 ≤ w265872 q t ∧ 5 * s + 2 ≤ w246861 s q t ∧
    10 * d * (2 * w182598 q m + 9 * d * q) ≤ w160667 s m κ d q t

def w790259 : Prop :=
  ∀ (R : Type) [CommRing R] (q r K' : ℕ) (G : MvPolynomial (Fin 2) R) (s₀ n₀ M : R), 2 ≤ r → G.IsHomogeneous q →
    ∀ i, (v748800 R r K' G s₀ n₀ M i).totalDegree ≤ q + r ^ 4 + K' + 1

def w357452 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (r K' : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (s₀ n₀ M : ℤ) (o : ℝ),
    2 ≤ r → 0 ≤ o → (∀ c, w168457 (G.coeff c) ≤ o) → r * v023688 s₀ ≤ o → v023688 n₀ ≤ o → v023688 M ≤ o →
    ∀ i c, w168457 ((v748800 (𝓞 F) r K' G s₀ n₀ M i).coeff c) ≤ 2 * o

def w489105 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d q r m K' : ℕ)
    (σ : Fin d → (𝓞 F →+* WittVector p K)) (G : MvPolynomial (Fin 2) (𝓞 F)) (s₀ n₀ M : ℤ) (L : w541013 p K d q),
    (∀ i, L.v489398 i = map (σ i) G) → (∀ i, L.w417306 i = ![(s₀ : WittVector p K), n₀, M]) →
    (fun x : Fin 5 × Fin d => eval₂ ((WittVector.map (C : K →+* v129527 K (w025609 d r m))).comp (σ x.2))
        (fun y => w317477 p (w025609 d r m) K (y, x.2)) (v748800 (𝓞 F) r K' G s₀ n₀ M x.1)) =
      w247660 p K d r m (L.v064536 r K')

def w433849 : Prop :=
  w756441 → ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] (d q : ℕ)
    (σ : Fin d → (𝓞 F →+* WittVector p (w080701.w702044 p))),
    (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (w080701.w702044 p))) →
    ∀ (G : MvPolynomial (Fin 2) (𝓞 F)) (s₀ n₀ M : ℤ) (Δ w965044 : 𝓞 F) (u w : Polynomial (𝓞 F)), 1 ≤ q →
      G.IsHomogeneous q → Δ = w009707 G 0 1 * w965044 →
      u * w193011 G + w * Polynomial.derivative (w193011 G) = Polynomial.C w965044 →
      ¬ (p : ℤ) ∣ s₀ * n₀ * M * Algebra.norm ℤ Δ →
      ∃ L : w541013 p (w080701.w702044 p) d q, (∀ i, L.v489398 i = map (σ i) G) ∧
        ∀ i, L.w417306 i = ![(s₀ : WittVector p (w080701.w702044 p)), n₀, M]

def w761498 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] (d r m : ℕ)
    (σ : Fin d → (𝓞 F →+* WittVector p (w080701.w702044 p))) (z : w667447 r → 𝓞 F) (e : Fin d → ℕ),
    (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (w080701.w702044 p))) →
    ¬ (p : ℤ) ∣ Algebra.norm ℤ (z w667447.w136368) →
    ev (w080701.w702044 p) (w025609 d r m) (fun x => σ x.2 (z x.1))
      (w199037 p (w025609 d r m) (w080701.w702044 p) (∏ i, X (w667447.w136368, i) ^ e i)) ≠ 0

def w198344 : Prop :=
  ∀ cF : ℕ → ℕ → ℕ → ℕ, w797187 cF → w292731 → w756441 → ∀ s m κ d q t J₀ Q : ℕ, 1 ≤ d → 3 ≤ q →
    w149250 q s (w246861 s q t) m κ →
    w763284 d (w667447 (w265872 q t)) (Fin 5) (m + 1) (d + 1) (w160667 s m κ d q t) J₀ Q →
    w706379 d q (1 / (t + 1)) (v088870 cF s m d q t J₀ Q)

def w171228 : Prop :=
  w699090 → w876514 → w592813 → w790259 → w357452 → w489105 → w433849 → w761498 → w198344

end w439130.w000119
