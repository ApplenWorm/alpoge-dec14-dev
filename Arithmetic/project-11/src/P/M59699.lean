import Q.M32042
import P.M36453

noncomputable section

namespace w403962.w759676

open MvPolynomial w548559 w357961.w560388.w846893

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]

structure w440855 (R : Type) [CommRing R] [Algebra K R] (s H : ℕ) where
  space : ℕ → Submodule K R
  mono : Monotone space
  one_mem : (1 : R) ∈ space 0
  mul_mem : ∀ {a b x y}, x ∈ space a → y ∈ space b → x * y ∈ space (a + b)
  finite : ∀ D, Module.Finite K (space D) ∧ Module.finrank K (space D) ≤ H * (D + 1) ^ s

abbrev w049458 (R : Type) [CommRing R] (s m : ℕ) := MvPolynomial (Fin s × Fin m) R

def w272743 {s m : ℕ} (i : Fin s) (v : Fin s × Fin m) : ℕ :=
  if v.1 = i then p ^ (v.2 + 1 : ℕ) else 0

def w087422 {s m : ℕ} (v : Fin s × Fin m) : ℕ := (v.2 + 1) * p ^ (v.2 + 1 : ℕ)

def w474016 {R σ : Type} [CommRing R] [Algebra K R] (x : σ → R)
    (P : MvPolynomial σ (WittVector p K)) : R :=
  eval₂ ((algebraMap K R).comp (WittVector.constantCoeff (p := p) (R := K))) x P

def w761600 {A σ : Type} [CommRing A] [Algebra K A] (x : σ → WittVector p A)
    (P : MvPolynomial σ (WittVector p K)) : WittVector p A :=
  eval₂ (w548559.w220534 p K A) x P

def w058437 {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) : WittVector p A :=
  WittVector.mk p fun j => match j with
    | 0 => x₀
    | j + 1 => if h : j < m then y ⟨j, h⟩ else 0

structure w727860 {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : w440855 K R s H)
    (g : ℕ) (y : R) (ξ : Fin s → R) where
  i₀ : Fin s
  P : MvPolynomial (Option (Fin s)) (WittVector p K)
  u : R
  u' : R
  w015335 : P.totalDegree < g
  mem : y ∈ Φ.space 1 ∧ (∀ i, ξ i ∈ Φ.space 1) ∧ u ∈ Φ.space 1 ∧ u' ∈ Φ.space 1
  w712243 : w474016 p K (fun o : Option (Fin s) => o.elim y ξ) P = 0
  w625676 : u * w474016 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv none P) = 1
  w896026 :
    u' * w474016 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some i₀) P) = 1

def w727860.w094605 {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}
    {Φ : w440855 K R s H} {g : ℕ} {y : R} {ξ : Fin s → R} (E : w727860 p K Φ g y ξ) : R :=
  -(E.u * w474016 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some E.i₀) E.P))

def w727860.w608686 {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}
    {Φ : w440855 K R s H} {g : ℕ} {y : R} {ξ : Fin s → R} (E : w727860 p K Φ g y ξ) : R :=
  -(E.u' * w474016 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv none E.P))

structure w591980 {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : w440855 K R s H)
    (g : ℕ) (B : Type) where
  ξ : B → Fin s → R
  w005195 : B → Fin s → R
  inv : ∀ β i, ξ β i * w005195 β i = 1 ∧ ξ β i ∈ Φ.space 1 ∧ w005195 β i ∈ Φ.space 1
  root : B
  parent : B → B
  depth : B → ℕ
  depth_le : ∀ β, depth β ≤ s
  w371636 : depth root = 0
  pos : B → Fin s
  exchange : ∀ β, β ≠ root → w727860 p K Φ g (ξ (parent β) (pos β)) (ξ β)
  step : ∀ β h, depth (parent β) < depth β ∧ (exchange β h).i₀ = pos β ∧
    ∀ i ≠ pos β, ξ (parent β) i = ξ β i
  jac : B → R
  w075627 : jac root = 1
  w270071 : ∀ β h, jac β = jac (parent β) * (exchange β h).w094605

structure w591980.w281707 {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}
    {Φ : w440855 K R s H} {g : ℕ} {B : Type} (𝒯 : w591980 p K Φ g B) (m : ℕ) (A : Type)
    [CommRing A] [Algebra K A] where
  f : R →ₐ[K] A
  x : B → Fin s → WittVector p A
  coeff_zero : ∀ β i, (x β i).coeff 0 = f (𝒯.ξ β i)
  coeff_eq : ∀ β ≠ 𝒯.root, ∀ i ≠ 𝒯.pos β, ∀ j ≤ m, (x (𝒯.parent β) i).coeff j = (x β i).coeff j
  w979661 : ∀ β h, ∀ j ≤ m, (w761600 p K
    (fun o : Option (Fin s) => o.elim (x (𝒯.parent β) (𝒯.pos β)) (x β))
      (𝒯.exchange β h).P).coeff j = 0

def w193775 (R : Type) [CommRing R] {s : ℕ} (m : ℕ) (e : Fin s → ℤ) (i₀ : Fin s) :
    w049458 R s m →ₐ[R] w049458 R s m :=
  aeval fun v => ((w058437 p (A := w049458 R s m) 1 (fun j => X (i₀, j)) ^
      (e v.1 % (p : ℤ) ^ m).toNat *
    (if v.1 = i₀ then 1 else w058437 p (A := w049458 R s m) 1 fun j => X (v.1, j)) :
      WittVector p (w049458 R s m))).coeff (v.2 + 1)

def w842368 : Prop :=
  ∀ (s g H l c' : ℕ) (B R : Type) [Fintype B] [CommRing R] [Algebra K R]
    (Φ : w440855 K R s H) (𝒯 : w591980 p K Φ g B), 0 < s → 0 < g → 0 < H →
    2 * 2 ^ l ≤ p → 100 * Fintype.card B * H * (2000 * g * s ^ 3) ^ s < 2 ^ c' →
    let m := 2 ^ l; let c := 4 * c'
    ∃ (Q : v129527 K fun _ : Fin s => m + 1) (q : B → w049458 R s m), Q ≠ 0 ∧
      Q ∈ w271546 p _ K 1 (s * (l + c + 1) : ℕ) ∧
      (∀ β, (∀ b, (q β).coeff b ∈ Φ.space (27 * g * s ^ 2 * c * p ^ m)) ∧
        w821299 (w087422 p) ((m * s * (l + c) + c) * p ^ m) (q β) ∧
        ∀ e i₀, w821299 (w272743 p i₀) ((l + c + ∑ i, (e i).natAbs) * p ^ m)
          (w193775 p R m e i₀ (q β))) ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (z : 𝒯.w281707 p K m A) (β : B),
        w357961.w560388.w846893.ev K _ (z.x 𝒯.root) Q =
          z.f (𝒯.jac β * ∏ i, 𝒯.ξ β i) ^ (l * p ^ m) *
            eval₂ z.f.toRingHom
              (fun v => (z.x β v.1).coeff (v.2 + 1) * z.f (𝒯.w005195 β v.1) ^ p ^ (v.2 + 1 : ℕ)) (q β)

end w403962.w759676
