import P.M30886
import P.M49770
import P.M29971
import P.M70218

noncomputable section
namespace w439130.w078010.w044297
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217 w439130.w906888
open w439130.V.v748001 (w714333)
open w357961.w080701 (w702044)

structure v999155 (p : ℕ) [Fact p.Prime] (α β κ : Type) [Fintype α] [Fintype β] [Fintype κ] where
  n : ℕ
  N : ℕ
  k : ℕ
  H : ℕ
  len : ℕ
  t : ℕ
  c : ℕ
  k' : ℕ
  den : MvPolynomial α (v608917 p)
  num : β → MvPolynomial α (v608917 p)
  ρ : κ → MvPolynomial α (v608917 p)
  u : ℕ → α
  τ : (α ⊕ β) ⊕ Bool → ℝ
  γ : ℕ → ℝ
  w054410 : 0 < n
  w698356 : c = ((N + n + k + t + 2) * (H + 2) ^ len) ^ 10
  w724485 : c ^ 3 ≤ k'
  w827875 : den.totalDegree ≤ N
  num_le : ∀ l, (num l).totalDegree ≤ N
  w462804 : ∀ i, (ρ i).totalDegree ≤ N
  w270539 : ∀ l, 0 ≤ τ l ∧ τ l ≤ t
  w313984 : w445050 p (w702044 p) n (β := β) den ≠ 0
  T : w007973 (w702044 p) n (α ⊕ β) →ₗ[w702044 p] w007973 (w702044 p) n (α ⊕ β)
  w194135 : ∀ F A, T (pull p (w702044 p) n .inl F * A) = pull p (w702044 p) n .inl F * T A
  T_one : T 1 = w445050 p (w702044 p) n (β := β) den ^ n
  w073507 : ∀ (ω : α ⊕ β → ℝ) (t₀ δ : ℝ) A, 0 ≤ t₀ → (∀ l, 0 ≤ ω l ∧ ω l ≤ t₀) → A ∈ w271546 p _ (w702044 p) ω δ →
    T A ∈ w271546 p _ (w702044 p) ω (δ + t₀ * (n * N + N + 1 : ℕ))
  w830762 : ∀ (b : ℕ) A, 1 ≤ b → A ∈ w271546 p _ (w702044 p) 1 b → w138053 p (w702044 p) n den num A →
    w445050 p (w702044 p) n (β := β) den ^ (n * (b - 1)) * T A ∈
      w783971 p (w702044 p) n b (rel p (w702044 p) n den num) * w271546 p _ (w702044 p) 1 (b + n * N * b : ℕ)
  w572395 : w455595 p (w702044 p) n
  w953084 : w439130.V.v748001.w800262
  w630204 : w570292

namespace v999155
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ] (D : v999155 p α β κ)

def w691975 : w007973 (w702044 p) D.n α := (w092630 p (w702044 p) (w317477 p _ (w702044 p)) D.den).coeff 0 ^ p ^ (D.n - 1)

abbrev Field : Type := FractionRing (w007973 (w702044 p) D.n α)

def w937253 : w300491 p α D.Field := fun a =>
  WittVector.map (algebraMap (w007973 (w702044 p) D.n α) D.Field) (w317477 p (fun _ : α => D.n) (w702044 p) a)

def w849071 : WittVector p D.Field := Ring.inverse (w092630 p (w702044 p) D.w937253 D.den)

def v779970 : w300491 p (α ⊕ β) D.Field := Sum.elim D.w937253 fun l => D.w849071 * w092630 p (w702044 p) D.w937253 (D.num l)

def w032541 : w007973 (w702044 p) D.n (α ⊕ β) →ₐ[w702044 p] D.Field := ev (w702044 p) _ D.v779970

def v814383 (b : ℝ) : Submodule (w702044 p) D.Field := w714333 p (w702044 p) D.n (fun o : Option α => o.elim D.w849071 D.w937253) b

def v064536 : Submodule (w702044 p) D.Field := w712334 p (w702044 p) D.n D.k fun i => w092630 p (w702044 p) D.w937253 (D.ρ i)

def w779231 (𝒞 : ℕ → Submodule (w702044 p) D.Field) : Prop :=
  𝒞 0 = ⊥ ∧ (∀ a < D.len, 𝒞 (a + 1) ≤ D.v814383 D.k ∧ ∀ q ∈ 𝒞 (a + 1),
    ∃ P R : w007973 (w702044 p) D.n (α ⊕ β), P ∈ w271546 p _ _ (D.τ ∘ .inl) (D.γ a) ∧ P ∈ w271546 p _ _ 1 D.k ∧ R ∈ w271546 p _ _ 1 D.k ∧
      q ∈ Submodule.span (w702044 p) {D.w032541 P} * D.v814383 D.k ⊔ (𝒞 a ⊔ D.v064536) * D.v814383 D.k ∧
      D.w032541 (P - w397321 p (w702044 p) D.n (D.u a) * R) ∈ (𝒞 a ⊔ D.v064536) * D.v814383 D.k) ∧
  (1 : D.Field) ∈ (𝒞 D.len ⊔ D.v064536) * D.v814383 D.k

def v919740 : w300491 p (Option (β ⊕ κ)) (w007973 (w702044 p) D.n ((α ⊕ β) ⊕ Bool)) := fun i =>
  eval₂ (WittVector.map C) (w317477 p _ (w702044 p)) (w902689 D.den D.num D.ρ i)

def v485645 (j : ℕ) : (α ⊕ β) ⊕ Bool := if j % 3 = 1 then .inl (.inl (D.u (j / 3))) else .inr true

def w986759 (j : ℕ) : ℕ := if j % 3 = 1 then D.H * (D.H + 2) ^ (j / 3) else D.c + 1

def bound (j : ℕ) : ℝ :=
  if j % 3 = 1 then ((D.H + 1) * (D.H + 2) ^ (j / 3) : ℕ) * D.γ (j / 3) + (D.t * (D.n * D.N + D.N + 1) : ℕ) else D.c

def w767405 (j : ℕ) : Submodule (w702044 p) (w007973 (w702044 p) D.n ((α ⊕ β) ⊕ Bool)) :=
  w793878 p D.n D.k' (w902689 D.den D.num D.ρ) D.v485645 D.w986759 D.τ D.bound j

def w175660 : Submodule (w702044 p) (w007973 (w702044 p) D.n ((α ⊕ β) ⊕ Bool)) := w783971 p (w702044 p) D.n D.k' D.v919740

def w799342 : w007973 (w702044 p) D.n α →ₐ[w702044 p] w007973 (w702044 p) D.n ((α ⊕ β) ⊕ Bool) := pull p (w702044 p) D.n fun a => .inl (.inl a)

def w091450 : w007973 (w702044 p) D.n (α ⊕ β) →ₐ[w702044 p] w007973 (w702044 p) D.n ((α ⊕ β) ⊕ Bool) := pull p (w702044 p) D.n .inl

def v225305 : ℕ := (D.N + 2) * (D.k + 1)

def w810337 (a : ℕ) : ℕ := D.v225305 * ((D.H + 2) ^ (D.len + 1) - (D.H + 2) ^ (a + 1)) + D.v225305 * (D.H + 2) ^ D.len

def w184295 : ℕ := 2 * D.v225305 * (D.H + 2) ^ (2 * D.len)

def w657352 : ℕ := D.n * D.w184295

def w576900 (𝒞 : ℕ → Submodule (w702044 p) D.Field) (a : ℕ) : Prop :=
  ∀ y ∈ (𝒞 a ⊔ D.v064536) ^ ((D.H + 2) ^ a) * D.v814383 (D.w810337 a), ∀ Q : w007973 (w702044 p) D.n α,
    algebraMap _ D.Field Q = algebraMap _ D.Field D.w691975 ^ D.w657352 * y →
    D.w799342 Q ∈ (D.w767405 (3 * a) ⊔ D.w175660) * w271546 p _ (w702044 p) 1 (D.c ^ 2 : ℕ)

end v999155
end w439130.w078010.w044297
