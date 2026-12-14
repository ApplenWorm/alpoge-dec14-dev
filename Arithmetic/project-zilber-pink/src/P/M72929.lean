module
public import P.M30483
public import P.M70818
public import P.M42796
public import P.M05796
public import P.M57983

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L) {sc : w816080}

theorem w178017.w362110 (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a)
    {E : w131897 → ZMod ((P : ℕ) ^ n)} (hE : w369767 E) {Γ : Type} {Z : w131897 → Γ} (w512847 : Loc Z) :
    0 ≤ w530770 (w.v886128.v439092 P n a E) (w851296 (w.A.res P) Z) := by
  exact w.v886128.w362110 P ha hE w512847

theorem w178017.w514595.w949213 {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.w514595 sc β q a)
    {X : w131897 → w778835 w.D q} (hX : w369767 X) {P : Nat.Primes} (hP : P ∈ sc.ω.S) :
    ∃ E : w131897 → ZMod ((P : ℕ) ^ sc.n), w.w625872 P sc.n sc.τ E (w.w623945 β X) := by
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  obtain ⟨E, hE⟩ := w.w104564 (J.w131364 hP) (n := sc.n) (β := β) hX
  refine ⟨E, hE.mono ?_⟩
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have w768970 : (P : ℝ) ≤ sc.Y := (sc.w694196 P hP).2
  have hP0 : (0 : ℝ) ≤ P := by positivity
  have w773064 : ((P : ℕ) ^ sc.n : ℕ) ≤ sc.Y ^ sc.n := by
    push_cast
    exact pow_le_pow_left₀ hP0 w768970 _
  have w046396 := J.hat
  have hd : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.v304463
  rw [div_le_iff₀ hq]
  have w597482 : 0 ≤ sc.Y ^ sc.n := le_trans (by positivity) w773064
  push_cast at w773064 ⊢
  nlinarith

theorem w178017.w083655 {x x' : w.W.M.F} {R R' B B' e e' δ S K η ε : ℝ} (hx : w.v090508 x R B e)
    (hx' : w.v090508 x' R' B' e') (hδ : 0 < δ) (hS : R + 2 * δ ≤ S) (hS' : R' + 2 * δ ≤ S) (hK : 0 < K)
    (ω : v052466) (hω : w.w231743 ω) (h : ω.w953472 ε fun P => dist (w.v040221 P x) (w.v040221 P x') ≤ η)
    (hε : ε + (Fintype.card w.D : ℝ) * (B + B' + w.w809109 * S * (2 * S / δ)) / (K * ω.Λ) < 1) :
    (w225675 x ^ 2 + w225675 x' ^ 2 - (η + 2 * (e + e' + 4 * δ) + √(8 * S * K)) ^ 2) / 2 ≤ w530770 x x' := by
  have hd := w.w761885 hx hx' hδ hS hS' hK ω hω h hε
  have hsq : dist x x' ^ 2 ≤ (η + 2 * (e + e' + 4 * δ) + √(8 * S * K)) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg hd 2
  show _ ≤ (w225675 x ^ 2 + w225675 x' ^ 2 - dist x x' ^ 2) / 2
  linarith

theorem w178017.w514595.w204845 {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.w514595 sc β q a) {X : w131897 → w778835 w.D q} (hX : w369767 X) {Γ : Type} {Z : w131897 → Γ} (w512847 : Loc Z) :
    sc.ω.w953472 sc.e fun P => dist (w.v040221 P (J.Y X)) (w.v040221 P (w851296 w.W Z)) ≤
      sc.e + √((w225675 (J.Y X) + sc.e) ^ 2 + H Z) := by
  have hN : sc.ω.w953472 sc.e _ := J.names X hX
  refine v052466.w953472.mono _ hN le_rfl ?_
  intro P hP hQ
  have hSp : P ∈ w.w467740 := J.w131364 hP
  obtain ⟨E, hE⟩ := J.w949213 w hX hP
  obtain ⟨c, h1, hpos⟩ : ∃ c : (w.A.res P).M.F,
      dist (w.v040221 P (J.Y X)) c ≤ sc.e ∧ 0 ≤ w530770 c (w851296 (w.A.res P) Z) :=
    ⟨w.v886128.v439092 P sc.n a E, hQ E hE, w.w362110 P J.w321324 hE.w405995 w512847⟩
  rw [w.w936106 hSp w512847]
  have w484146 : w225675 (w851296 (w.A.res P) Z) ^ 2 = H Z := w761826 w512847
  have hr : w225675 (w.v040221 P (J.Y X)) = w225675 (J.Y X) := (w.w986725 hSp (J.Y X)).2
  have hnc : w225675 c ≤ w225675 (J.Y X) + sc.e := by
    have w631905 := dist_triangle c (w.v040221 P (J.Y X)) 0
    have w860464 : dist c (w.v040221 P (J.Y X)) ≤ sc.e := by rw [dist_comm]; exact h1
    have hc0 : w225675 c = dist c 0 := rfl
    have hr0 : w225675 (w.v040221 P (J.Y X)) = dist (w.v040221 P (J.Y X)) 0 := rfl
    linarith
  have hdc : dist c (w851296 (w.A.res P) Z) ≤ √((w225675 (J.Y X) + sc.e) ^ 2 + H Z) := by
    apply Real.le_sqrt_of_sq_le
    rw [v758105]
    have h0 := w603083 c
    nlinarith
  calc dist (w.v040221 P (J.Y X)) (w851296 (w.A.res P) Z)
      ≤ dist (w.v040221 P (J.Y X)) c + dist c (w851296 (w.A.res P) Z) := dist_triangle _ _ _
    _ ≤ sc.e + √((w225675 (J.Y X) + sc.e) ^ 2 + H Z) := add_le_add h1 hdc

end w883580.Field.v690086
