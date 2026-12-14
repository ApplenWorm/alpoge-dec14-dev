import P.M59699

noncomputable section
namespace w403962.w759676
open MvPolynomial w548559 w357961.w560388.w846893

structure w251255 (Λ 𝒜 : Type) [CommRing Λ] [CommRing 𝒜] [Algebra Λ 𝒜] (s g ρ : ℕ)
    (G B : Type) where
  gen : G → 𝒜
  fr : B → Fin s → G
  fr' : B → Fin s → G
  inv : ∀ β i, gen (fr β i) * gen (fr' β i) = 1
  root : B
  par : B → B
  rk : B → ℕ
  pos : B → Fin s
  w768924 : ∀ β, rk β ≤ s
  w947049 : rk root = 0
  step : ∀ β ≠ root, rk (par β) < rk β ∧ ∀ i ≠ pos β, fr (par β) i = fr β i
  P : B → MvPolynomial (Option (Fin s)) Λ
  u : B → G
  u' : B → G
  deg : ∀ β, (P β).totalDegree < g
  rel : ∀ β ≠ root,
    aeval (fun o : Option (Fin s) => gen (o.elim (fr (par β) (pos β)) (fr β))) (P β) = 0 ∧
    gen (u β) * aeval (fun o : Option (Fin s) => gen (o.elim (fr (par β) (pos β)) (fr β)))
        (pderiv none (P β)) = 1 ∧
    gen (u' β) * aeval (fun o : Option (Fin s) => gen (o.elim (fr (par β) (pos β)) (fr β)))
        (pderiv (some (pos β)) (P β)) = 1
  jac : B → 𝒜
  w075627 : jac root = 1
  w270071 : ∀ β ≠ root, jac β * gen (u' β) = -(jac (par β) * gen (u β))
  δ : MvPolynomial (Fin s) Λ
  ω : Fin (ρ + 1) → 𝒜
  w692732 : ω 0 = 1
  w657911 : IsUnit (aeval (fun i => gen (fr root i)) δ) ∧ δ.totalDegree ≤ g
  table : ∀ x a, ∃ μ : Fin (ρ + 1) → MvPolynomial (Fin s) Λ, (∀ b, (μ b).totalDegree ≤ g) ∧
    aeval (fun i => gen (fr root i)) δ * gen x * ω a =
      ∑ b, aeval (fun i => gen (fr root i)) (μ b) * ω b

namespace w251255
variable {Λ 𝒜 G B : Type} [CommRing Λ] [CommRing 𝒜] [Algebra Λ 𝒜] {s g ρ : ℕ}

def w632952 (M : w251255 Λ 𝒜 s g ρ G B) (β : B) : 𝒜 :=
  M.jac β * ∏ i, M.gen (M.fr β i)

end w251255

abbrev w979338 (s m : ℕ) := (Option (Fin s) × Fin (m + 1)) ⊕ Fin s

variable (p : ℕ) [Fact p.Prime]

def w112940 {s m : ℕ} : w979338 s m → ℕ := Sum.elim (fun v => p ^ (v.2 : ℕ)) fun _ => 1

def w398704 {s m : ℕ} {A : Type} [CommRing A] (u : WittVector p A)
    (u' : Fin s → WittVector p A) (t : Fin s → A) : w979338 s m → A :=
  Sum.elim (fun v => (v.1.elim u u').coeff v.2) t

variable (K : Type) [Field K] [CharP K p]

def w251255.w615009 {Λ 𝒜 G B : Type} [CommRing Λ] [CommRing 𝒜] [Algebra Λ 𝒜] {s g ρ : ℕ}
    (M : w251255 Λ 𝒜 s g ρ G B) (σ : Λ →+* WittVector p K) (l m D κ : ℕ)
    (Q : v129527 K fun _ : Fin s => m + 1) (β : B) (e : Fin s → ℤ) (ε N : ℕ) : Prop :=
  ∃ R : MvPolynomial (G ⊕ w979338 s m) K, w821299 (Sum.elim 1 0) D R ∧
    w821299 (Sum.elim 0 (w112940 p)) κ R ∧
    ∀ (S : Type) [CommRing S] [Algebra K S] (χ : 𝒜 →+* TruncatedWittVector p (m + 1) S)
      (u : WittVector p S) (u' : Fin s → WittVector p S) (t : Fin s → S),
      (∀ c, χ (algebraMap Λ 𝒜 c) =
        WittVector.truncate (m + 1) (WittVector.map (algebraMap K S) (σ c))) →
      IsUnit (u.coeff 0) → (∀ i, t i * (u' i).coeff 0 = u.coeff 0 ^ ε) →
      (∀ i, χ (M.gen (M.fr β i)) * WittVector.truncate (m + 1) u ^ (-e i).toNat =
        WittVector.truncate (m + 1) (u ^ (e i).toNat * u' i)) →
      u.coeff 0 ^ N * ev K _ (fun i => (χ (M.gen (M.fr M.root i))).out) Q =
        (χ (M.w632952 β)).coeff 0 ^ (l * p ^ m) *
          aeval (Sum.elim (fun a => (χ (M.gen a)).coeff 0) (w398704 p u u' t)) R

def w865998 : Prop :=
  ∀ (Λ 𝒜 G B : Type) [CommRing Λ] [CommRing 𝒜] [Algebra Λ 𝒜] [Fintype B] [DecidableEq B]
    (s g ρ l c' : ℕ) (M : w251255 Λ 𝒜 s g ρ G B) (σ : Λ →+* WittVector p K), 0 < s →
    2 * 2 ^ l ≤ p →
    100 * Fintype.card B * ((ρ + 1) * g ^ s) * (2000 * g * s ^ 3) ^ s < 2 ^ c' →
    ∃ Q : v129527 K (fun _ : Fin s => 2 ^ l + 1), Q ≠ 0 ∧ Q ∈ w271546 p _ K 1 (s * (l + 4 * c' + 1) : ℕ) ∧
      ∀ β,
        M.w615009 p K σ l (2 ^ l) (27 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l)
          (4 * (2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l) Q β 0 0 0 ∧
        (∀ e : Fin s → ℤ, (∃ i, ¬ (p : ℤ) ∣ e i) →
          M.w615009 p K σ l (2 ^ l) (27 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l)
            (4 * (2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l) Q β e 0
            (min (l + 4 * c' + ∑ i, (e i).natAbs) (2 ^ l * s * (l + 4 * c') + 4 * c') *
              p ^ 2 ^ l)) ∧
        ∀ e : Fin s → ℤ,
          M.w615009 p K σ l (2 ^ l) (27 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l)
            (4 * (2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l) Q β e 1
            ((2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l)

def w735239 {R : Type} [CommRing R] [Algebra K R] {s m : ℕ} (V : Submodule K R) (κ : ℕ)
    (q : w049458 R s m) (e : Fin s → ℤ) (ε N : ℕ) : Prop :=
  ∃ w358701 : MvPolynomial (w979338 s m) R, (∀ a, w358701.coeff a ∈ V) ∧ w821299 (w112940 p) κ w358701 ∧
    ∀ (A : Type) [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (x u' : Fin s → WittVector p A)
      (u : WittVector p A) (x' t : Fin s → A), (∀ i, (x i).coeff 0 * x' i = 1) →
      IsUnit (u.coeff 0) → (∀ i, t i * (u' i).coeff 0 = u.coeff 0 ^ ε) →
      (∀ i, ∀ j ≤ m, (x i * u ^ (-e i).toNat).coeff j = (u ^ (e i).toNat * u' i).coeff j) →
      u.coeff 0 ^ N *
          eval₂ f.toRingHom (fun v => (x v.1).coeff (v.2 + 1) * x' v.1 ^ p ^ (v.2 + 1 : ℕ)) q =
        eval₂ f.toRingHom (w398704 p u u' t) w358701

def w735338 : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra K R] (s m W : ℕ) (V : Submodule K R)
    (q : w049458 R s m),
    (∀ b, q.coeff b ∈ V) → w821299 (w087422 p) W q → w735239 p K V (2 * W) q 0 0 0

def w442344 : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra K R] (s m W : ℕ) (V : Submodule K R)
    (q : w049458 R s m),
    (∀ b, q.coeff b ∈ V) → w821299 (w087422 p) W q →
    ∀ (e : Fin s → ℤ) (i₀ : Fin s) (N : ℕ), ¬ (p : ℤ) ∣ e i₀ →
      w821299 (w272743 p i₀) N (w193775 p R m e i₀ q) →
      w735239 p K V (4 * W) q e 0 (min N W)

def w752820 : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra K R] (s m W : ℕ) (V : Submodule K R)
    (q : w049458 R s m),
    (∀ b, q.coeff b ∈ V) → w821299 (w087422 p) W q → ∀ e : Fin s → ℤ,
      w735239 p K V (2 * W) q e 1 W

def w561688 : Prop :=
  ∀ (A : Type) [CommRing A] [CharP A p] (m : ℕ) (e : ℤ) (x u u' : WittVector p A) (x' a : A),
    x.coeff 0 * x' = 1 → u.coeff 0 * a = 1 →
    (∀ j ≤ m, (x * u ^ (-e).toNat).coeff j = (u ^ e.toNat * u').coeff j) →
    ∀ j ≤ m, (WittVector.teichmuller p x' * x).coeff j =
      ((WittVector.teichmuller p a * u) ^ (e % (p : ℤ) ^ m).toNat *
        (WittVector.teichmuller p (x' * u.coeff 0 ^ e.toNat * a ^ (-e).toNat) * u')).coeff j

def w864250 : Prop :=
  ∀ (R A ι κ : Type) [CommRing R] [CommRing A] (f : R →+* A) (d : ι → ℕ) (N : ℕ)
    (q : MvPolynomial ι R) (y : ι → A) (G : ι → MvPolynomial κ R) (z : κ → A) (i₀ : κ),
    w821299 d N q → (∀ v, z i₀ ^ d v * y v = eval₂ f z (G v)) →
    z i₀ ^ N * eval₂ f y q =
      eval₂ f z (∑ b ∈ q.support, C (q.coeff b) * X i₀ ^ (N - Finsupp.weight d b) *
        ∏ v ∈ b.support, G v ^ b v)

def w270025 : Prop :=
  ∀ (s g ρ : ℕ) (R G : Type) [CommRing R] [Algebra K R] (T : Fin s → R) (gen : G → R)
    (δ : MvPolynomial (Fin s) K) (ω : Fin (ρ + 1) → R), ω 0 = 1 → IsUnit (aeval T δ) →
    δ.totalDegree ≤ g → 0 < g →
    (∀ x a, ∃ μ : Fin (ρ + 1) → MvPolynomial (Fin s) K, (∀ b, (μ b).totalDegree ≤ g) ∧
      aeval T δ * gen x * ω a = ∑ b, aeval T (μ b) * ω b) →
    ∃ Φ : w440855 K R s ((ρ + 1) * g ^ s), ∀ D,
      Φ.space D = (restrictTotalDegree G K D).map (aeval gen).toLinearMap

def w169707 : Prop :=
  w842368 p K → w735338 p K → w442344 p K → w752820 p K →
    w270025 K → w865998 p K

def w516008 : Prop := w864250 → w735338 p K

def w729504 : Prop := w561688 p → w864250 → w442344 p K

def w016976 : Prop := w561688 p → w864250 → w752820 p K

end w403962.w759676
