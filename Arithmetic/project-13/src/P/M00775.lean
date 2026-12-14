import P.M90124
import P.M18430

open MvPolynomial Finsupp
noncomputable section
namespace w439130.w846084
open w357961.w560388.w846893

def v696127 {r n : ℕ} (S : Set (v973332 (w158898 r n))) : Prop :=
  ∀ v ∈ S, ∀ u : v973332 (w158898 r n), u.1.1 = v.1.1 → u.1.2 ≤ v.1.2 → u ∈ S

def w472901 {K : Type} [Field K] {r n : ℕ} (J : Ideal (v129527 K (w158898 r n)))
    (S : Set (v973332 (w158898 r n))) : Prop :=
  ∃ R ∈ J, R ≠ 0 ∧ R ∈ supported K S

def w379328 (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {r n : ℕ}
    (q : Ideal (v129527 K (w158898 r n))) (θ : ℝ)
    (F : v129527 K (w158898 r n)) : Prop := ∀ I, v957260 p 1 I ≤ θ → D p K I F ∈ q

def w794885 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r n : ℕ) (S : Set (v973332 (w158898 r n))), v696127 S →
    ∀ I, ∀ F ∈ supported K S, D p K I F ∈ supported K S

def w479054 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r n : ℕ) (S : Set (v973332 (w158898 r n))), v696127 S →
    ∃ τ : v129527 K (w158898 r n) →ₐ[K] MvPolynomial {v // v ∉ S} (v129527 K (w158898 r n)),
      w473735 (fun v => p ^ v.1.2) (Function.Embedding.subtype (· ∉ S)) τ ∧
      ∀ Q β, (τ Q).coeff β = D p K (β.mapDomain Subtype.val) Q

def w342158 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] (r m : ℕ)
      (S : Set (v973332 (w158898 r (m + 1))))
    (Q : v129527 K (w158898 r (m + 1))) (c : ℝ) (γ δ e : ℕ), v696127 S → Q ∈ w271546 p _ K 1 γ → 0 < δ → δ ≤ γ →
        γ + 1 ≤ e * δ →
    w472901 (w652669 p c Q) S → ∃ (ρ : ℕ) (R : v129527 K (w158898 r (m + 1))), 0 < ρ ∧ R ≠ 0 ∧ R ∈ supported K S ∧
      R ∈ w652669 p (c + δ) Q ^ ρ ∧ R ∈ w271546 p _ K 1 (γ * Sᶜ.ncard.factorial * e ^ Sᶜ.ncard * ρ : ℕ)

def w247159 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r n : ℕ) (q : Ideal (v129527 K (w158898 r n)))
      (Q R : v129527 K (w158898 r n))
    (c δ : ℝ) (ρ : ℕ), 0 < ρ → w652669 p (c + δ) Q ≤ q → R ∈ w652669 p c Q ^ ρ → w379328 p q (ρ * δ) R

def w144530 : Prop :=
  ∀ (σ A : Type) [CommRing A] [IsDomain A] (w : σ → ℝ) (F G : MvPolynomial σ A), ∀ a ∈ F.support,
      ∀ b ∈ G.support,
    (∃ c ∈ (F * G).support, weight w c ≤ weight w a + weight w b) ∧
      ∃ c ∈ (F * G).support, weight w a + weight w b ≤ weight w c

def w457580 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r n : ℕ) (q : Ideal (v129527 K (w158898 r n)))
      (R : v129527 K (w158898 r n)) (θ : ℝ),
    q.IsPrime → R ≠ 0 → R ∈ w271546 p _ K 1 (p * θ) → w379328 p q θ R →
    ∃ F, Irreducible F ∧ F ∣ R ∧ ∀ a ∈ F.support, w379328 p q (v957260 p 1 a / p) F

def w263877 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (r n : ℕ)
      (F : v129527 K (w158898 r n)),
    Irreducible F → ∃ v : v973332 (w158898 r n), v.1.2 = 0 ∧ D p K (single v 1) F ≠ 0

def w491570 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (r m : ℕ)
    (S : Set (v973332 (w158898 r (m + 1)))) (y : v973332 (w158898 r (m + 1))) (Q : v129527 K (w158898 r (m + 1))) (c : ℝ)
    (γ δ e : ℕ),
    v696127 S → y.1.2 ≠ 0 → Q ∈ w271546 p _ K 1 γ → 0 < δ → δ ≤ γ → γ + 1 ≤ e * δ →
    Sᶜ.ncard.factorial * e ^ (Sᶜ.ncard + 1) ≤ p → w472901 (w652669 p c Q) S →
        w472901 (w652669 p (c + 2 * δ) Q) (S \ {y})

def w470843 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (r m : ℕ)
      (Q : v129527 K (w158898 r (m + 1)))
    (γ δ e : ℕ), Q ≠ 0 → Q ∈ w271546 p _ K 1 γ → 0 < δ → δ ≤ γ → γ + 1 ≤ e * δ →
        (r * m).factorial * e ^ (r * m) ≤ p →
    ∃ (ρ : ℕ) (R : v129527 K (w158898 r (m + 1))), 0 < ρ ∧ R ≠ 0 ∧ R ∈ supported K {v | v.1.2 = 0} ∧
      R ∈ w652669 p ((2 * (r * m) + 1) * δ) Q ^ ρ ∧
          R ∈ w271546 p _ K 1 (γ * (r * m).factorial * e ^ (r * m) * ρ : ℕ)

def w560482 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m : ℕ) (G : v129527 K (w158898 r (m + 1)))
      (γ : ℝ), G ≠ 0 →
    G ∈ supported K {v | v.1.2 = 0} → G ∈ w548977 p _ K 1 γ →
    ∃ (I : v174850 (w158898 r (m + 1))) (h : MvPolynomial (Fin r) K) (δ : ℕ), v957260 p 1 I ≤ r ∧ h ≠ 0 ∧
        h.IsHomogeneous δ ∧
      (δ : ℝ) ≤ γ ∧ w199037 p _ K h = D p K I G

def w401401 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m B : ℕ) (θ : ℝ)
      (R : v129527 K (w158898 1 (m + 1))), B < p →
    0 ≤ θ → R ∈ supported K {v | v.1.2 = 0} → R ∈ w271546 p _ K 1 (B * θ) →
    (∀ ω : Fin 1 → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) → R ∈ w084218 _ K (w664217 p K ω) 1 θ) → R = 0

def w520191 {d n : ℕ} (l : Fin d) (v : v973332 (w158898 1 n)) : v973332 (w158898 d n) := ⟨(l, v.1.2), v.2⟩

def w289575 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d n : ℕ) (l : Fin d) (b : v174850 (w158898 d n)),
    (∀ v ∈ b.support, v.1.1 ≠ l) → ∃ c : v129527 K (w158898 d n) →ₗ[K] v129527 K (w158898 1 n),
      (∀ Q I, (c Q).coeff I = Q.coeff (b + Finsupp.mapDomain (w520191 l) I)) ∧
      ∀ (Q : v129527 K (w158898 d n)) (z : ℤ), c (v159054 _ K (w664217 p K (Pi.single l z)) Q) =
          v159054 _ K (w664217 p K fun _ => z) (c Q)

def w561481 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p],
    w142816 p K

def w049882 : Prop := v253241 → w479054 → w342158
def w451583 : Prop := w144530 → w457580
def w196897 : Prop := w794885 → w212733 → w864461 → w144530 →
    w342158 →
  w247159 → w457580 → w263877 → w491570
def w138035 : Prop := w342158 → w491570 → w470843
def w180373 : Prop := w470843 → w247159 → w401401 → w756646 1
def w280465 : Prop := w289575 → w756646 1 → ∀ d, w756646 d
def w556550 : Prop := (∀ d, w756646 d) → w158538 w892680
def w906296 : Prop := w470843 → w805746 → w560482 → w561481
def w815987 : Prop := w561481 → w711835
def w920640 : Prop := w711835 → w874774
def w917105 : Prop := w874774 → w616844 E.v692232.v356608 E.v692232.w053105 w634447

theorem w278427 (dep : w898168) (w831843 : w068381) (rem : w784897)
    (wt : w708594)
    (dvd : w212733) (two : w864461) (mon : w181083) (det : w222860)
    (red : w708268)
    (w007366 : w917975) (w107538 : w794885) (w652334 : w479054) (pow : w049882)
    (w986246 : w247159)
    (ext : w144530) (w856761 : w451583) (w183657 : w263877) (w269312 : w196897)
    (w095070 : w138035)
    (low : w560482) (w652651 : w401401) (w525304 : w289575) (g₁ : w180373) (w113447 : w280465)
    (w342267 : w556550)
    (w382967 : w906296) (el : w815987) (cc : w920640) (w364621 : w917105) :
    w158538 w892680 ∧ w711835 ∧ w874774 ∧ w616844 E.v692232.v356608 E.v692232.w053105 w634447 ∧ ∀ d,
        w756646 d :=
  have hp := pow (det rem wt dvd (mon dep w831843)) w652334
  have hz := w095070 hp (w269312 w107538 dvd two ext hp w986246 (w856761 ext) w183657)
  have he := el (w382967 hz (w007366 (red dep w831843)) low)
  ⟨w342267 (w113447 w525304 (g₁ hz w986246 w652651)), he, cc he, w364621 (cc he), w113447 w525304 (g₁ hz w986246 w652651)⟩

end w439130.w846084
