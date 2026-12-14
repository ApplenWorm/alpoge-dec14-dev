module
public import P.M76719
public import P.M44901
public import P.M22455
public import P.M08549

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace w883580.Field.w865716
open w357961 w357961.w080701 w903466 w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable (w : w883580.Field.v690086.w178017 L) {sc : w816080} (G : w865716 (w.v072991 1) w.w809109) {G₀ e₀ ε₀ : ℝ}
  (a : ℕ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)

def w612997 (J : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.w223076 sc.ω τ' (G.w990750 k) sc.n (a r τ') G₀ G₀ e₀ sc.τ ε₀) : w.W.M.F :=
  w381257 (Finset.range G.n ×ˢ Finset.univ) fun w212697 => (J (G.n - w212697.1) w212697.1 w212697.2).Y (G.X w212697.1)

def w148614 (J : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.w223076 sc.ω τ' (G.M k) sc.n (a r τ') G₀ G₀ e₀ sc.τ ε₀) : w.W.M.F :=
  w381257 (Finset.range G.n ×ˢ Finset.univ) fun w212697 =>
    (J (G.n - w212697.1) w212697.1 w212697.2).Y fun o => w909024 (w.v072991 1) (G.M w212697.1) (G.w641148 w212697.1 o)

structure w077896 (c : ℕ) (sc : w816080) (g : w566519) (p₀ : v921748 L) (τ₀ τ₁ : L ≃ₐ[ℚ] L) (G₀ e₀ ε₀ : ℝ) : Prop where
  w654594 : w.w451918 c sc g
  w003953 : p₀.1.P = G.q₀
  w727326 : ∀ k < G.n, p₀.1.ι (w974472 G.n τ₀ τ₁ (G.n - 1 - k) • G.π k) = 0
  w993878 : ((G.q₀ : ℕ) : ℝ) ≤ sc.T
  w804391 : G.n ≤ sc.n + 1
  card_le : ((G.n : ℝ) + 2) * (Fintype.card w.D : ℝ) ≤ sc.T
  w990192 : sc.T ^ c ≤ (G.u : ℝ)
  w432583 : 8 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) / G.u ≤ sc.τ
  w059889 : ∀ P ∈ sc.ω.S,
    4 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.w005243 : ℝ) ≤ sc.τ / 8
  w627466 : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ (G.w005243 : ℝ)
  size_le : ((G.n : ℝ) + 2) * (Fintype.card w.D : ℝ) * Real.log ((G.S * G.u * G.B₀ * G.w005243 : ℕ) : ℝ) ≤ sc.T
  w694187 : 0 < e₀
  share : ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ε₀ + sc.e / 2 ≤ 1 / 10
  w880505 : 60 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * e₀ ≤ sc.e
  w001496 : 1 ≤ G₀
  w198360 : Real.log (G₀ / e₀) ≤ sc.T
  w137594 : 50 * w.w809109 * (((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ)) ^ 2 * sc.T * G₀ ≤ sc.G
  w372963 : 3600 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * e₀ ≤ sc.e
  w241515 : (50 * w.w809109 * (((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) + 2) ^ 2 * sc.T) ^ 2 * G₀ ≤ sc.G

end w883580.Field.w865716
