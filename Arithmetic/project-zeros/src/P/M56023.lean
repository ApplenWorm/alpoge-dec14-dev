module
public import P.M22798
public import P.M97387
public import P.M22455
public import P.M08549

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace w920300.v705012
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

structure w944255 (g : w566519) (n R : ℕ) (w501155 : ℕ → (L ≃ₐ[ℚ] L)) (ϑ : ℝ) where
  S : ℕ → (L ≃ₐ[ℚ] L) → v088177 g
  l : ℕ → ℕ
  Lw : ℕ → ℕ
  w514851 : ∀ r τ' i, (S r τ').φ i = 1
  w079639 : ∀ r τ' i, (S r τ').f i ≤ n
  w559472 : ∀ τ' i, (S 0 τ').f i = 0
  w599225 : ∀ r < R, Real.exp ((Lw r : ℝ) * g.η) ≤ ϑ
  w239707 : ∀ r < R, ∀ i, (S (r + 1) (w501155 r)).f i =
    (S r (w501155 r)).f i + if l r ≤ i ∧ i < l r + Lw r then 1 else 0
  w875135 : ∀ r < R, ∀ τ', τ' ≠ w501155 r → (S (r + 1) τ').f = (S r τ').f

def w944255.w740982 {g : w566519} {n R : ℕ} {w501155 : ℕ → (L ≃ₐ[ℚ] L)} {ϑ : ℝ} (C : w944255 g n R w501155 ϑ) (r : ℕ) : w354910 L :=
  fun τ' => (C.S r τ').w321324

variable {w : w178017 L} {sc : w816080} {w229224 : ℕ} {B : ℝ}

def w716325 (ℛ : v476373 w sc w229224 B) (G : w865716 (w.v072991 1) w.w809109) (a : ℕ → w354910 L) : w.W.M.F :=
  w381257 (Finset.range G.n) fun k => ℛ.w293067 (a (G.n - k)) (G.w990750 k) (G.X k)

def w854494 (ℛ : v476373 w sc w229224 B) (G : w865716 (w.v072991 1) w.w809109) (a : ℕ → w354910 L) : w.W.M.F :=
  w381257 (Finset.range G.n) fun k => ℛ.w293067 (a (G.n - k)) (G.M k) fun o => w909024 (w.v072991 1) (G.M k) (G.w641148 k o)

structure w947575 (w : w178017 L) (G : w865716 (w.v072991 1) w.w809109) (c : ℕ) (sc : w816080) (g : w566519) (p₀ : v921748 L)
    (w501155 : ℕ → (L ≃ₐ[ℚ] L)) : Prop where
  w654594 : w.w451918 c sc g
  w003953 : p₀.1.P = G.q₀
  w727326 : ∀ k < G.n, p₀.1.ι (w501155 (G.n - 1 - k) • G.π k) = 0
  w993878 : ((G.q₀ : ℕ) : ℝ) ≤ sc.T
  card_le : ((G.n : ℝ) + 2) * (Fintype.card w.D : ℝ) ≤ sc.T
  w990192 : sc.T ^ c ≤ (G.u : ℝ)
  w432583 : 8 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) / G.u ≤ sc.τ
  w059889 : ∀ P ∈ sc.ω.S,
    4 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.w005243 : ℝ) ≤ sc.τ / 8
  w627466 : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ (G.w005243 : ℝ)
  size_le : ((G.n : ℝ) + 2) * (Fintype.card w.D : ℝ) * Real.log ((G.S * G.u * G.B₀ * G.w005243 : ℕ) : ℝ) ≤ sc.T

end w920300.v705012
