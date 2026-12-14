module
public import P.M57805
public import P.M14724
public import P.M49949

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex MvPolynomial Filter Topology

def w533910 : Prop :=
  ∀ g M : ℕ, 0 < M → ∃ L : ℕ, 0 < L ∧
    ∃ Φ : MvPolynomial (w935068 g M ⊕ Frame g M) ℂ →ₗ[ℂ] ((w574215 g → ℤ) → ℂ),
      (∀ G T, Φ G T ≠ 0 → ∀ x : Fin g → ℝ, 0 ≤ ∑ p : w574215 g, (T p : ℝ) * x p.1.1 * x p.1.2) ∧
      (∀ G (τ : Matrix (Fin g) (Fin g) ℂ), w137641 τ →
        HasSum (fun T : w574215 g → ℤ =>
            Φ G T * exp (2 * Real.pi * I * (∑ p : w574215 g, (T p : ℂ) * τ p.1.1 p.1.2) / L))
          (aeval (w167748 M τ) G)) ∧
      (∀ m T, IsAlgebraic ℚ (Φ (monomial m 1) T)) ∧
      ∀ G, (∀ τ, w137641 τ → aeval (w167748 M τ) G = 0) → Φ G = 0

def w560408 : Prop :=
  ∀ g M : ℕ, 0 < M → ∀ G : MvPolynomial (w935068 g M ⊕ Frame g M) ℂ,
    (∀ τ, w137641 τ → aeval (w167748 M τ) G = 0) →
      G ∈ Submodule.span ℂ {G' | (∀ τ, w137641 τ → aeval (w167748 M τ) G' = 0) ∧
        ∀ m, IsAlgebraic ℚ (G'.coeff m)}

def w638157 : Prop :=
  ∀ g M : ℕ, ∃ K : ℝ, ∀ k : ℕ, 1 ≤ k →
    ∀ s : Finset (MvPolynomial (w935068 g M ⊕ Frame g M) ℂ),
      (∀ G ∈ s, G.IsWeightedHomogeneous (w098135 g M) k) →
      LinearIndependent ℂ (fun G : s => fun τ : {τ : Matrix (Fin g) (Fin g) ℂ // w137641 τ} =>
        aeval (w167748 M τ.1) G.1) →
      (s.card : ℝ) ≤ K * (k : ℝ) ^ (g * (g + 1) / 2)

def w738488 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∃ h : MvPolynomial (w935068 g M ⊕ Frame g M) ℂ,
      (∃ τ, w137641 τ ∧ eval (w167748 M τ) h ≠ 0) ∧
      ∀ x : w935068 g M ⊕ Frame g M → ℂ,
        (∀ G : MvPolynomial (w935068 g M ⊕ Frame g M) ℂ,
          (∀ τ, w137641 τ → eval (w167748 M τ) G = 0) → eval x G = 0) →
        eval x h ≠ 0 → ∃ τ, w137641 τ ∧ ∃ s : ℂ,
          x = Sum.elim (fun c => s * w667951 M τ c)
            (fun f => s ^ w277345 g * w593078 M τ f)

namespace w044864

variable {g M : ℕ} {ε : Type}

def w235675 {σ : Type} (F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ) :
    Ideal (MvPolynomial σ ℚ) :=
  RingHom.ker (aeval (R := ℚ) fun s (τ : {τ : Matrix (Fin g) (Fin g) ℂ // w137641 τ}) => F s τ.1)

def w317447 (M : ℕ) (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) :
    w935068 g M ⊕ (Frame g M ⊕ ε) → Matrix (Fin g) (Fin g) ℂ → ℂ :=
  Sum.elim (fun c τ => w667951 M τ c) (Sum.elim (fun f τ => w593078 M τ f) E)

def w207365 (g M : ℕ) (w278660 : ε → ℕ) : w935068 g M ⊕ (Frame g M ⊕ ε) → ℕ :=
  Sum.elim (fun _ => 1) (Sum.elim (fun _ => w277345 g) w278660)

abbrev w798904 (M : ℕ) (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) :
    Ideal (MvPolynomial (w935068 g M ⊕ (Frame g M ⊕ ε)) ℚ) :=
  w235675 (w317447 M E)

abbrev w592864 (M : ℕ) (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) : Type :=
  MvPolynomial (w935068 g M ⊕ (Frame g M ⊕ ε)) ℚ ⧸ w798904 M E

def w944295 (g M : ℕ) (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) (w278660 : ε → ℕ) : Prop :=
  ∃ _ : (w798904 M E).IsPrime,
    (∀ P ∈ w798904 M E, ∀ m,
      weightedHomogeneousComponent (w207365 g M w278660) m P ∈ w798904 M E) ∧
    (∀ y, ∃ q : Polynomial (MvPolynomial (w935068 g M) ℚ), q.Monic ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)) ∈ w798904 M E) ∧
    (∀ s, ContinuousOn (w317447 M E s) {τ | w137641 τ}) ∧
    (∀ Q ∉ w798904 M E, ∀ τ, w137641 τ →
      τ ∈ closure {τ' | w137641 τ' ∧ aeval (fun s => w317447 M E s τ') Q ≠ 0}) ∧
    ∀ P Q : MvPolynomial (w935068 g M ⊕ (Frame g M ⊕ ε)) ℚ,
      Q ∉ w798904 M E →
      IsIntegral (w592864 M E)
        (algebraMap (w592864 M E) (FractionRing (w592864 M E))
            (Ideal.Quotient.mk _ P) /
          algebraMap (w592864 M E) (FractionRing (w592864 M E))
            (Ideal.Quotient.mk _ Q)) →
      ∃ v : Matrix (Fin g) (Fin g) ℂ → ℂ, ContinuousOn v {τ | w137641 τ} ∧ ∀ τ, w137641 τ →
        aeval (fun s => w317447 M E s τ) Q * v τ =
          aeval (fun s => w317447 M E s τ) P

def w863826 : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ∀ f : Frame g M,
    ∃ q : Polynomial (MvPolynomial (w935068 g M) ℚ), q.Monic ∧
      (∀ i, (q.coeff i).IsHomogeneous (w277345 g * (q.natDegree - i))) ∧
      ∀ τ, w137641 τ →
        (q.map (aeval (R := ℚ) (w667951 M τ)).toRingHom).eval (w593078 M τ f) = 0

def w132271 : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    w944295 g M (ε := Empty) Empty.elim Empty.elim

end w044864

open w044864

def w835869 : Prop := w533910 → w560408

def w331094 : Prop :=
  w533910 → w796597 → w826121 → w676422 →
    w189456 → w889558 → w638157

def w019110 : Prop := w638157 → w597083

def w101961 : Prop :=
  w793265 → w738488 → w287867 → w014670 → w560408 →
    w095048 → w895087 → w994056 → w863826

def w741858 : Prop :=
  w863826 → w014670 → w095048 → w895087 →
    w994056 → w276099 → w132271

end w439130.w611278
