module
public import P.M07304
public import Q.M31110

@[expose] public section

noncomputable section
namespace w439130.w966260.v052606
open MvPolynomial w548559 w357961.w560388.w846893

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]

def w403795 {S : Type} [CommRing S] (Φ : w560912 S) (α : ℕ) (γ : ℤ) (m : ℕ) (a : WittVector p S) : Prop :=
  ∀ j ≤ m, a.coeff j ∈ Φ.F ((γ + α * j) * (p : ℤ) ^ j)

def w048226 : Prop := ∀ (S : Type) [CommRing S] [CharP S p] (Φ : w560912 S) (α m : ℕ), Monotone Φ.F →
  (∃ Ψ : w560912 (WittVector p S), Monotone Ψ.F ∧ ∀ γ a, a ∈ Ψ.F γ ↔ w403795 p Φ α γ m a) ∧
  (∀ γ a, w265716 Φ γ m a → w403795 p Φ α γ m a ∧ (a.coeff 0 = 0 → w403795 p Φ α (γ - α) m a)) ∧
  ∀ γ (ι : Type) (t : Finset ι) (a : ι → WittVector p S), (∀ i ∈ t, w403795 p Φ α γ m (a i)) →
    ∀ j, 1 ≤ j → j ≤ m →
      (∑ i ∈ t, a i).coeff j - ∑ i ∈ t, (a i).coeff j ∈ Φ.F ((γ - α + α * j) * (p : ℤ) ^ j)

def w738273 : Prop := ∀ (Λ W σ : Type) [CommRing Λ] [CommRing W] [Fintype σ] [DecidableEq σ] (c : Λ →+* W)
  (Ψ : w560912 W) (κ δ g : ℕ) (a h : σ → W) (P : MvPolynomial σ Λ), Monotone Ψ.F → (∀ x, c x ∈ Ψ.F 0) →
  (∀ i, a i ∈ Ψ.F κ ∧ h i ∈ Ψ.F (-(δ : ℤ))) → P.totalDegree ≤ g →
  eval₂ c a P ∈ Ψ.F ((κ * g : ℕ) : ℤ) ∧
    eval₂ c (a + h) P - eval₂ c a P - ∑ i, eval₂ c a (pderiv i P) * h i ∈ Ψ.F ((κ * g : ℕ) - 2 * (δ : ℤ))

def w568536 : Prop := ∀ (Λ S σ : Type) [CommRing Λ] [CommRing S] [CharP S p] [Fintype σ] [DecidableEq σ]
  (c : Λ →+* WittVector p S) (a : σ → WittVector p S) (P : MvPolynomial σ Λ) (j : ℕ),
  (eval₂ c a P).coeff (j + 1) = ∑ i, (eval₂ c a (pderiv i P)).coeff 0 ^ p ^ (j + 1) * (a i).coeff (j + 1) +
    (eval₂ c (fun i => v463352.v159054 j (a i)) P).coeff (j + 1)

def w914589 : Prop := w738273 → w568536 p

def w549586 {s : ℕ} (g : ℕ) (i₀ i : Fin s) : ℕ := if i = i₀ then 4 * g else 8 * g

def w808482 {s m : ℕ} (g α : ℕ) (i₀ : Fin s) (x : ℤ) (b : Fin s × Fin m →₀ ℕ) : ℤ :=
  x - α * Finsupp.weight (w944057 p) b + ∑ i, (w549586 g i₀ i : ℤ) * Finsupp.weight (w125640 p i) b

def w002191 {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : w943908 K R s H) {m : ℕ} (g α : ℕ) (i₀ : Fin s) (x : ℤ)
    (Q : w632181 R s m) : Prop :=
  ∀ b, (w808482 p g α i₀ x b < 0 → Q.coeff b = 0) ∧ Q.coeff b ∈ Φ.F (w808482 p g α i₀ x b).toNat

def w145357 : Prop := ∀ (s H m g α : ℕ) (R : Type) [CommRing R] [Algebra K R] (Φ : w943908 K R s H) (i₀ : Fin s),
  ∃ Ψ : w560912 (w632181 R s m), Monotone Ψ.F ∧ (∀ x Q, Q ∈ Ψ.F x ↔ w002191 p K Φ g α i₀ x Q) ∧
    (∀ (D : ℕ) r, r ∈ Φ.F D → C r ∈ Ψ.F D) ∧
    ∀ v : Fin s × Fin m, X v ∈ Ψ.F ((α * ((v.2 : ℕ) + 1) - w549586 g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1))

def w031176 : Prop := ∀ (s g H m : ℕ) (R : Type) [CommRing R] [Algebra K R] (Φ : w943908 K R s H) (y : R)
  (ξ : Fin s → R) (E : v883623 p K Φ g y ξ), 0 < g → ∃ η : Fin m → w632181 R s m,
    (∀ α ≥ 8 * g, ∀ j : Fin m, w002191 p K Φ g α E.i₀ ((α * ((j : ℕ) + 1) - 4 * g : ℤ) * (p : ℤ) ^ ((j : ℕ) + 1))
      (C (E.M' ^ p ^ ((j : ℕ) + 1)) * η j)) ∧
    ∀ (A : Type) [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (Y : WittVector p A) (x : Fin s → WittVector p A),
      Y.coeff 0 = f y → (∀ i, (x i).coeff 0 = f (ξ i)) →
      (∀ j ≤ m, (w059637 p K (fun o : Option (Fin s) => o.elim Y x) E.P).coeff j = 0) →
      ∀ j : Fin m, Y.coeff ((j : ℕ) + 1) = eval₂ f.toRingHom (fun v => (x v.1).coeff ((v.2 : ℕ) + 1)) (η j)

def w090059 : Prop := w048226 p → w738273 → w568536 p → w145357 p K → w031176 p K

def v448075 {s m : ℕ} (l y w₀ : ℕ) (b : Fin s × Fin m →₀ ℕ) : Prop :=
  (∀ i, |(Finsupp.weight (w125640 p i) b : ℤ) - l * p ^ m| ≤ y * p ^ m) ∧
    Finsupp.weight (w944057 p) b ≤ w₀ ∧ w₀ ≤ Finsupp.weight (w944057 p) b + y * p ^ m

def v225764 {R : Type} [CommRing R] {s m : ℕ} (i₀ : Fin s) (η : Fin m → w632181 R s m) (M' : R) (N : ℕ)
    (Q : w632181 R s m) : w632181 R s m :=
  C (M' ^ N) * aeval (fun v : Fin s × Fin m => if v.1 = i₀ then η v.2 else X v) Q

def w175769 : Prop := ∀ (s H m g l c w₀ D : ℕ) (R : Type) [CommRing R] [Algebra K R] (Φ : w943908 K R s H)
  (i₀ : Fin s) (M M' : R) (η : Fin m → w632181 R s m) (Q : w632181 R s m), M * M' = 1 → M ∈ Φ.F g → M' ∈ Φ.F g →
  (∀ α ≥ 8 * g, ∀ j : Fin m, w002191 p K Φ g α i₀ ((α * ((j : ℕ) + 1) - 4 * g : ℤ) * (p : ℤ) ^ ((j : ℕ) + 1))
    (C (M' ^ p ^ ((j : ℕ) + 1)) * η j)) →
  (∀ b ∈ Q.support, v448075 p l c w₀ b) → (∀ b, Q.coeff b ∈ Φ.F D) →
  w821299 (w944057 p) w₀ (v225764 i₀ η M' (l * p ^ m) Q) ∧
    ∀ y ≥ c, ∀ b, v448075 p l y w₀ b → (v225764 i₀ η M' (l * p ^ m) Q).coeff b ∈ Φ.F (D + 25 * g * s * y * p ^ m)

def w412580 : Prop := w145357 p K → w175769 p K

def w883176 {R : Type} [CommRing R] {s m : ℕ} (ξ w005195 : Fin s → R) (N : ℕ) (Q : w632181 R s m) : w632181 R s m :=
  C ((∏ i, w005195 i) ^ N) * aeval (fun v : Fin s × Fin m => C (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v) Q

def w739749 : Prop := ∀ (s H m l c w₀ D : ℕ) (R : Type) [CommRing R] [Algebra K R] (Φ : w943908 K R s H)
  (ξ w005195 : Fin s → R) (Q : w632181 R s m),
  (∀ i, ξ i * w005195 i = 1 ∧ ξ i ∈ Φ.F 1 ∧ w005195 i ∈ Φ.F 1) → (∀ b ∈ Q.support, v448075 p l c w₀ b) →
  (∀ b, Q.coeff b ∈ Φ.F D) →
  w821299 (w944057 p) w₀ (w883176 p ξ w005195 (l * p ^ m) Q) ∧
    (∀ b, (w883176 p ξ w005195 (l * p ^ m) Q).coeff b ∈ Φ.F (D + s * c * p ^ m)) ∧
    ∀ (A : Type) [CommRing A] (f : R →+* A) (x : Fin s × Fin m → A), eval₂ f x Q =
      f (∏ i, ξ i) ^ (l * p ^ m) *
        eval₂ f (fun v => x v * f (w005195 v.1) ^ p ^ ((v.2 : ℕ) + 1)) (w883176 p ξ w005195 (l * p ^ m) Q)

def w970494 : Prop := ∀ (s m : ℕ) (R : Type) [CommRing R] [Algebra K R] (e : Fin s → ℤ) (i₀ : Fin s) (Q : w632181 R s m),
  (∀ N, w821299 (w944057 p) N Q → w821299 (w944057 p) N (w537215 p R m e i₀ Q)) ∧
  (∀ V : Submodule K R, (∀ b, Q.coeff b ∈ V) → ∀ b, (w537215 p R m e i₀ Q).coeff b ∈ V) ∧
  ∀ (A : Type) [CommRing A] (f : R →+* A) (v' : Fin s × Fin m → A), eval₂ f v' (w537215 p R m e i₀ Q) =
    eval₂ f (fun v => ((v821038 p 1 (fun j => v' (i₀, j)) ^ (e v.1 % (p : ℤ) ^ m).toNat *
      (if v.1 = i₀ then 1 else v821038 p 1 fun j => v' (v.1, j)) : WittVector p A)).coeff ((v.2 : ℕ) + 1)) Q

open Classical in
def w234217 {s m : ℕ} (x : ENNReal) (A : (Fin s × Fin m →₀ ℕ) → Prop) : ENNReal :=
  ∑' b, if A b then x ^ Finsupp.weight (w944057 p) b else 0

def w647782 : Prop := ∀ (s l : ℕ), 2 * 2 ^ l ≤ p → ∃ x : ENNReal, 0 < x ∧ x < 1 ∧ x ^ p ^ 2 ^ l = 2⁻¹ ∧
  w234217 p (s := s) (m := 2 ^ l) x (fun _ => True) ≠ 0 ∧ w234217 p (s := s) (m := 2 ^ l) x (fun _ => True) ≠ ⊤

def w317964 : Prop := ∀ (s l : ℕ) (x : ENNReal), 2 * 2 ^ l ≤ p → 0 < x → x < 1 → x ^ p ^ 2 ^ l = 2⁻¹ →
  ∀ (i : Fin s) (y : ℕ),
    2 ^ (y / 2) * w234217 p (m := 2 ^ l) x (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (w125640 p i) b) ≤
      4 * w234217 p (s := s) (m := 2 ^ l) x (fun _ => True)

def w186662 : Prop := ∀ (s l : ℕ) (x : ENNReal), 2 * 2 ^ l ≤ p → 0 < x → x < 1 → x ^ p ^ 2 ^ l = 2⁻¹ →
  ∀ (i : Fin s) (y : ℕ),
    2 ^ y * w234217 p (m := 2 ^ l) x (fun b => Finsupp.weight (w125640 p i) b + y * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤
      2 * w234217 p (s := s) (m := 2 ^ l) x (fun _ => True)

def w448165 : Prop := ∀ (s l : ℕ), 2 * 2 ^ l ≤ p → ∃ x : ENNReal, 0 < x ∧ x < 1 ∧ x ^ p ^ 2 ^ l = 2⁻¹ ∧
  w234217 p (s := s) (m := 2 ^ l) x (fun _ => True) ≠ 0 ∧ w234217 p (s := s) (m := 2 ^ l) x (fun _ => True) ≠ ⊤ ∧
  ∀ (i : Fin s) (y : ℕ),
    2 ^ (y / 2) * w234217 p (m := 2 ^ l) x (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (w125640 p i) b) ≤
      4 * w234217 p (s := s) (m := 2 ^ l) x (fun _ => True) ∧
    2 ^ y * w234217 p (m := 2 ^ l) x (fun b => Finsupp.weight (w125640 p i) b + y * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤
      2 * w234217 p (s := s) (m := 2 ^ l) x (fun _ => True)

def w940290 : Prop := ∀ (s g n₀ l c' : ℕ), 0 < s → 0 < g → 0 < n₀ → 2 * 2 ^ l ≤ p →
  100 * n₀ * (2000 * g * s ^ 3) ^ s < 2 ^ c' →
  let m := 2 ^ l; let c := 4 * c'
  ∃ w₀ : ℕ, n₀ * ((∑ᶠ (y : ℕ) (_ : c < y), {b : Fin s × Fin m →₀ ℕ | v448075 p l y w₀ b ∧ ¬ v448075 p l (y - 1) w₀ b}.ncard *
        (52 * g * s ^ 2 * y * p ^ m) ^ s) +
      ∑ᶠ (e : Fin s → ℤ) (i₀ : Fin s), {b : Fin s × Fin m →₀ ℕ | Finsupp.weight (w944057 p) b ≤ w₀ ∧
        (l + c + ∑ i, (e i).natAbs) * p ^ m < Finsupp.weight (w125640 p i₀) b}.ncard * (52 * g * s ^ 2 * c * p ^ m) ^ s) <
    {b : Fin s × Fin m →₀ ℕ | v448075 p l c w₀ b}.ncard * (p ^ m + 1) ^ s

def w129932 : Prop := w448165 p → w940290 p

def w959609 : Prop := ∀ (U R ι : Type) [AddCommGroup U] [Module K U] [Module.Finite K U] [AddCommGroup R]
  [Module K R] [Fintype ι] (st : ι → ℕ) (f : ι → U →ₗ[K] R) (W : ι → Submodule K R), (∀ n, Module.Finite K (W n)) →
  (∀ n u, (∀ n', st n' < st n → f n' u = 0) → f n u ∈ W n) →
  ∑ n, Module.finrank K (W n) < Module.finrank K U → ∃ u ≠ 0, ∀ n, f n u = 0

def w770573 {R : Type} [CommRing R] [Algebra K R] {s H g m : ℕ} {Φ : w943908 K R s H} {B : Type}
    [DecidableEq B] (𝒯 : v370472 p K Φ g B) (η : B → Fin m → w632181 R s m) (N : ℕ) (Q₀ : w632181 R s m) :
    ℕ → B → w632181 R s m
  | 0, _ => Q₀
  | n + 1, β => if h : β = 𝒯.root then Q₀ else
      v225764 (𝒯.pos β) (η β) (𝒯.E β h).M' N (w770573 𝒯 η N Q₀ n (𝒯.par β))

def w048518 : Prop := ∀ (s g H m N : ℕ) (B R : Type) [DecidableEq B] [CommRing R] [Algebra K R]
  (Φ : w943908 K R s H) (𝒯 : v370472 p K Φ g B) (η : B → Fin m → w632181 R s m),
  (∀ β (h : β ≠ 𝒯.root) (A : Type) [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (Y : WittVector p A)
      (x : Fin s → WittVector p A), Y.coeff 0 = f (𝒯.ξ (𝒯.par β) (𝒯.pos β)) → (∀ i, (x i).coeff 0 = f (𝒯.ξ β i)) →
      (∀ j ≤ m, (w059637 p K (fun o : Option (Fin s) => o.elim Y x) (𝒯.E β h).P).coeff j = 0) →
      ∀ j : Fin m, Y.coeff ((j : ℕ) + 1) = eval₂ f.toRingHom (fun v => (x v.1).coeff ((v.2 : ℕ) + 1)) (η β j)) →
  ∀ (Q₀ : w632181 R s m) (A : Type) [CommRing A] [Algebra K A] (z : 𝒯.w300491 p K m A) (β : B),
    eval₂ z.f.toRingHom (fun v => (z.x 𝒯.root v.1).coeff ((v.2 : ℕ) + 1)) Q₀ =
      z.f (𝒯.jac β) ^ N *
        eval₂ z.f.toRingHom (fun v => (z.x β v.1).coeff ((v.2 : ℕ) + 1)) (w770573 p K 𝒯 η N Q₀ (𝒯.rk β) β)

def w409890 : Prop := w031176 p K → w175769 p K → w739749 p K → w970494 p K →
  w940290 p → w959609 K → w048518 p K → w286904 p K

end w439130.w966260.v052606
