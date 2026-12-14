import P.M57034
import P.M62871
import P.M26491

noncomputable section
namespace w403962.w003258

open w357961 w357961.w560388.w846893 NumberField Module _root_.w351061
open Fintype (card)
open w494645 w759676 w487073 w957938
variable (G : ℕ → ℕ)

section Covers
open Polynomial

def w308684 : Prop :=
  ∀ N c n : ℕ, ∃ c' ≤ G (N + c + n),
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
      (η S : Type) [CommRing S] [Algebra K S] (x : η → WittVector p S)
      (g : (WittVector p S)[X]) (θ : WittVector p S) (u : S),
      g.natDegree ≤ N → (∀ k, w685856 p K n x c (g.coeff k)) → g.eval θ = 0 →
      u * ((derivative g).eval θ).coeff 0 = 1 →
      w685856 p K n x c (WittVector.teichmuller p (θ.coeff 0)) →
      w685856 p K n x c (WittVector.teichmuller p u) → w685856 p K n x c' θ

def w313691 : Prop :=
  ∀ N M n k : ℕ, 0 < n → ∃ E k' : ℕ, E + k' ≤ G (N + M + n + k) ∧ 0 < E ∧
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η ζ Ω : Type) [Field Ω]
      [Algebra K Ω] (x : η → WittVector p Ω) (ε : Fin N → WittVector p Ω)
      (Z : Fin N → ζ → WittVector p Ω) (a : ζ → Fin (M + 1) → η) (R : v129527 K fun _ : ζ => n)
      (y : Ω),
      (∀ i, (w152110 ε i).coeff 0 ≠ 0) → (∀ j < N, ∃ l, (∏ i, (X - C (ε i))).coeff j = x l) →
      (∀ i w, ε i ^ M * Z i w = ∑ j, x (a w j) * ε i ^ (M - j)) → R ∈ w271546 p _ K 1 k →
      (∀ i, y = ev K _ (Z i) R) →
      (∑ i, w152110 ε i ^ E).coeff 0 ^ p ^ (n - 1) * y ∈ w714333 p K n x k'

def w029875 : Prop :=
  ∀ N E : ℕ, ∃ τ : MvPolynomial (Fin N) ℤ, w439130.V.w618655.v992012 (G (N + E)) τ ∧ w754724 E τ

def w923546 : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype ζ] [Fintype φ] (𝒜 : w413887 γ (σ ⊕ ν) ζ φ) (M g : ℕ)
    (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ), M + card ζ + card φ ≤ g →
    w080016 g 𝒜 → w439130.V.w618655.v992012 g τ →
    ∃ ℬ, w080016 (G g) ℬ ∧ w608149 𝒜 M τ ℬ

def w780614 : Prop :=
  ∀ N M n k : ℕ, 0 < n → ∃ E k' : ℕ, E + k' ≤ G (N + M + n + k) ∧ 0 < E ∧ k ≤ k' ∧
    ∀ (γ σ ν ζ φ : Type) (𝒜 : w413887 γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) τ ℬ,
      𝒜.W.natDegree = N → (∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M) →
      𝒜.w940079 I → w754724 E τ → w608149 𝒜 M τ ℬ →
      ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (w080701.w702044 p)) f Q₀,
        w215010 I c →
        w022963 𝒜 p n k c f Q₀ →
          ∃ R' ∈ w271546 p _ (w080701.w702044 p) 1 k', ℬ.w215566 p n c f Q₀ R'

def w080762 : Prop :=
  ∀ (γ σ ν ζ φ : Type) (𝒜 : w413887 γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ))
    (M E : ℕ) τ ℬ (d e : ℕ) (δ C r ρ : ℝ), 0 < E → 𝒜.w940079 I → w754724 E τ →
        w608149 𝒜 M τ ℬ →
    w649349 ℬ I d e δ C r ρ → w649349 𝒜 I d e δ C r ρ

end Covers

open MvPolynomial

def w221508 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : w972680 γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) (g : ℕ), w472808 𝓜 I → w402444 𝓜 I →
    w069064 g 𝓜 → ∃ N ≤ G g,
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n t : ℕ) (c : γ → WittVector p K),
      0 < n → w215010 I c →
      ∃ ρ : w300491 p Φ (v129527 (w330045 K n Φ) fun _ : Fin s => n),
      (∀ f, ∀ j < n, ((ρ f).coeff j).coeff 0 = 0 ∧
        ∀ J, ((ρ f).coeff j).coeff J ∈ w271546 p _ K 1 (N * v957260 p 1 J)) ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (T ε : w300491 p (Fin s) A) (Θ : WittVector p A)
        (v : w300491 p Φ A),
        w320435 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) T Θ v →
        (∀ J : v174850 fun _ : Fin s => n, t ≤ v957260 p 1 J → ev K _ ε (monomial J 1) = 0) →
        ∃ (w223361 : WittVector p A) (v' : w300491 p Φ A),
          w320435 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) (T + ε) w223361 v' ∧
          ∀ f, w931022 n (v' f) (v f * (1 + WittVector.map
            (eval₂Hom (ev K _ v).toRingHom fun x => (ε x.1.1).coeff x.1.2) (ρ f)))

def w766960 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : w972680 γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) (g : ℕ), w472808 𝓜 I → w402444 𝓜 I →
    w069064 g 𝓜 → ∀ n t : ℕ, 0 < n → ∃ D' ≤ G (g + n + t),
    ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (w080701.w702044 p)), w215010 I c →
      ∀ (κ : w241067 Φ B s) (l E k : ℕ) Q R, R ∈ w271546 p _ _ 1 k → κ.w042895 𝓜 l E p n c Q R →
      ∀ J, v957260 p 1 J ≤ t →
        ∃ R', R' ∈ w271546 p _ _ 1 (k + D' : ℕ) ∧ κ.w042895 𝓜 l (E + D') p n c (D p _ J Q) R'

def w527589 : Prop :=
  ∀ s n k : ℕ, 0 < n → ∃ e ≤ G (s + n + k), ∀ (p : ℕ) [Fact p.Prime], e < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (Q : w330045 K n (Fin s)), Q ≠ 0 →
    Q ∈ w271546 p _ K 1 k →
    ∃ (m : ℕ) (J : Fin m → v174850 fun _ : Fin s => n) (A : Fin m → w330045 K n (Fin s))
      (h : MvPolynomial (Fin s) K),
      h ≠ 0 ∧ h.totalDegree ≤ e ∧ w199037 p _ K h = ∑ i, A i * D p K (J i) Q ∧
      ∀ i, v957260 p 1 (J i) ≤ (2 * (s + 1) * n : ℕ) ∧ A i ∈ w271546 p _ K 1 e

def w432690 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : w972680 γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) (g : ℕ), w472808 𝓜 I → w402444 𝓜 I →
    w069064 g 𝓜 → ∀ n : ℕ, 0 < n →
    ∃ D' ≤ G (g + n), ∀ k a : ℕ, ∃ e ≤ G (g + n + k + a), ∀ (p : ℕ) [Fact p.Prime], e < p →
      ∀ c : γ → WittVector p (w080701.w702044 p), w215010 I c →
      ∀ Q₀ : w330045 (w080701.w702044 p) n (Fin s), Q₀ ≠ 0 → Q₀ ∈ w271546 p _ _ 1 k →
      ∃ (m : ℕ) (Q A : Fin m → w330045 (w080701.w702044 p) n (Fin s))
        (h : MvPolynomial (Fin s) (w080701.w702044 p)),
        h ≠ 0 ∧ h.totalDegree ≤ e ∧ w199037 p _ _ h = ∑ i, A i * Q i ∧
        ∀ i, A i ∈ w271546 p _ _ 1 e ∧
          ∀ (κ : w241067 Φ B s) (l E : ℕ) R₀, R₀ ∈ w271546 p _ _ 1 k → κ.w042895 𝓜 l E p n c Q₀ R₀ →
            ∃ R, R ∈ w271546 p _ _ 1 e ∧
              w241067.w042895 𝓜 { κ with N := a * κ.N } (a * l) (a * E + D') p n c (Q i) R

def w494267 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : w972680 γ s Φ B)
      (g₀ : ℕ),
    w069064 g₀ 𝓜 → ∃ g ρ : ℕ, g + ρ ≤ G g₀ ∧
    ∀ I : Ideal (MvPolynomial γ ℤ), w472808 𝓜 I →
    ∀ (Λ : Type) [CommRing Λ] (c : γ → Λ), w215010 I c →
    ∃ (𝒜 : Type) (_ : CommRing 𝒜) (_ : Algebra Λ 𝒜) (M : w251255 Λ 𝒜 s g ρ Φ B),
      w517946 𝓜 c M

def w111786 (g : ℕ) {Φ B : Type} {s : ℕ} (κ : w241067 Φ B s) : Prop :=
  (∀ i, (κ.e i).natAbs ≤ g) ∧ κ.ε + κ.N ≤ g

def w746291 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : w972680 γ s Φ B)
    (φ : Type) [Fintype φ] (κ : φ → w241067 Φ B s) (l D g : ℕ), w069064 g 𝓜 →
    l + D + card φ ≤ g → (∀ f, w111786 g (κ f)) →
    ∃ 𝒜 : w413887 γ (Fin s ⊕ Bool) (v298554 Φ s) φ, w080016 (G g) 𝒜 ∧
      (∀ I, w472808 𝓜 I → 𝒜.w940079 I) ∧
      (∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (w080701.w702044 p)) (f : φ) Q R,
        (κ f).w042895 𝓜 l D p n c Q R → 𝒜.w215566 p n c f Q R) ∧
      ∀ (F : Type) [Field F] (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ),
        w002467 c t 𝓜.dl ≠ 0 → w678977 c t ϑ 𝓜.W = 0 →
        (∀ f, w002467 c t 𝓜.dl * v f = w678977 c t ϑ (𝓜.el f)) →
        let x : Fin s ⊕ Bool → F := Sum.elim t fun j => u j
        w002467 c x 𝒜.D ≠ 0 ∧ w678977 c x ϑ 𝒜.W = 0 ∧
          (∀ f i, w678977 c x ϑ (𝒜.z f i) / w002467 c x 𝒜.D =
              (κ f).w719260 𝓜 v u i) ∧
          ∀ f, w678977 c x ϑ (𝒜.β f) / w002467 c x 𝒜.D = (κ f).w464261 𝓜 l D v u

def w018133 : Prop :=
  ∀ (Φ B : Type) [Fintype Φ] [Fintype B] (s g : ℕ), s + card Φ + card B ≤ g →
    {κ : w241067 Φ B s | w111786 g κ}.Finite ∧
      {κ : w241067 Φ B s | w111786 g κ}.ncard ≤ G g

def w967666 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : w972680 γ s Φ B) (g : ℕ),
    0 < s → w069064 g 𝓜 →
    ∃ D c : ℕ, D + c ≤ G g ∧ ∀ l : ℕ, ∃ n W k : ℕ, n + W + k ≤ G (g + l) ∧ 0 < n ∧
      ∀ (A : ℕ) (I : Ideal (MvPolynomial γ ℤ)), w472808 𝓜 I →
        w787351 𝓜 I {κ | κ.v732368 l c W A} l D n k (max k A)

def w675986 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : w972680 γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) (n k g : ℕ) (C : ℝ), w472808 𝓜 I →
    w402444 𝓜 I → w069064 g 𝓜 → 0 < n → n + k ≤ g → C ≤ g →
    ∃ e ≤ G g, ∀ (𝒞 : Set (w241067 Φ B s)) (l D p₀ d g' : ℕ) (C' r : ℝ),
      g + l + D + p₀ + d ≤ g' → C' ≤ g' → 1 ≤ g' * r → (∀ κ ∈ 𝒞, w111786 g' κ) →
      w787351 𝓜 I 𝒞 l D n k p₀ → ∃ ρ : ℝ, 1 ≤ G g' * ρ ∧
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ)
        (a : InfinitePlace F → w241067 Φ B s) (b : FinitePlace F → w241067 Φ B s),
        1 + Real.log |(discr F : ℝ)| ≤ ρ * J → w215010 I c → (∀ g, ht (c g) ≤ ρ * J) →
        ht ϑ ≤ C * J → (∀ f, ht (v f) ≤ C * J) → (∀ j, ht (u j : F) ≤ C' * J) →
        w002467 c t 𝓜.dl ≠ 0 → w678977 c t ϑ 𝓜.W = 0 →
        (∀ f, w002467 c t 𝓜.dl * v f = w678977 c t ϑ (𝓜.el f)) →
        (∀ w, a w ∈ 𝒞 ∧ ∀ i, w ((a w).w719260 𝓜 v u i) ≤ 1) →
        (∀ w, b w ∈ 𝒞 ∧ ∀ i, w ((b w).w719260 𝓜 v u i) ≤ 1) →
        d * J ≤ w403962.w136331
            (fun κ : w241067 Φ B s => κ.w464261 𝓜 l D v u) a b → w403962.w764877 e (r * J) t

def w145761 : Prop := ∀ G G', w439130.V.w618655.v383889 1 G G' → w308684 G'

def w099197 : Prop := ∀ G G', w439130.V.w618655.Lift G G' → w308684 G → w313691 G'

def w583646 : Prop := ∀ G G', w439130.V.w618655.v383889 1 G G' → w029875 G'

def w841575 : Prop := ∀ G G', w439130.V.w618655.Lift G G' → w923546 G'

def w706722 : Prop :=
  w895891 → ∀ G G', w439130.V.w618655.Lift G G' → w313691 G → w780614 G'

def w899584 : Prop :=
  w080762 → ∀ G G', w439130.V.w618655.Lift G G' → w029875 G → w923546 G →
    w780614 G → w439130.V.w618655.v477383.w457236 G (· = 1) →
      w439130.V.w618655.v477383.w457236 G' fun _ => True

def w888901 : Prop :=
  w272232 → w775825 → ∀ G G', w439130.V.w618655.Lift G G' → w221508 G'

def w470233 : Prop :=
  w383949 → ∀ G G', w439130.V.w618655.Lift G G' → w221508 G → w766960 G'

def w366720 : Prop :=
  w383949 → ∀ G G', w439130.V.w618655.v383889 1 G G' → w527589 G'

def w826988 : Prop :=
  ∀ G G', w439130.V.w618655.Lift G G' → w766960 G → w527589 G → w432690 G'

def w807408 : Prop := ∀ G G', w439130.V.w618655.Lift G G' → w494267 G'

def w034610 : Prop := ∀ G G', w439130.V.w618655.Lift G G' → w746291 G'

def w059939 : Prop := ∀ G G', w439130.V.w618655.Lift G G' → w018133 G'

def w757693 : Prop :=
  w664717 → (∀ (p : ℕ) [Fact p.Prime], w865998 p (w080701.w702044 p)) →
    ∀ G G', w439130.V.w618655.Lift G G' → w494267 G → w967666 G'

def w495651 : Prop :=
  ∀ G G', w439130.V.w618655.Lift G G' → w432690 G → w746291 G → w018133 G →
    (w439130.V.w618655.v477383.w457236 G fun _ => True) → w675986 G'

def w994975 : Prop :=
  w915604 → ∀ G G', w439130.V.w618655.Lift G G' → w967666 G → w675986 G →
      w439130.V.w618655.w731413 G'

end w403962.w003258
