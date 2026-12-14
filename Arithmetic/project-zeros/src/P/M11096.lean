module

public import P.M13618
public import P.M00099

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v173046.w020009

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter w920300.v477383 w920300.v173046 w920300.v173046.w811983
open w357961.w560388 v767560 w920300.w138643

variable {w : w883580.w178017}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

theorem w821919 {sc : w816080} (w890153 : w648824.w841544 sc) (v : v617641) (w573381 : ∀ u : ℤ, v = some u → |u| ≤ 2)
    (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (hst : ∀ α, w849085 sc.n (g α)) (hg : ∀ α m μ, g α m μ ≤ 1)
    (hQ' : ∀ α, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' α)
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (X : w131897 → ∀ α, ZMod (Q' α)) (A : w131897 → ∀ α, ZMod (Q α)) (w493827 : w369767 (v908891 X A))
    (P : Nat.Primes) (w572634 : P ∈ sc.ω.S)
    (E : w131897 → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n)) (hE : w369767 E)
    (w669738 : ∀ α, v780494 (fun o => E o α ≠ w398963 _ (fun o' => ((X o' α).val : ℤ)) o) ≤ sc.τ / sc.T) :
    dist ((w.core P).v133105 (w831599 X (w334957 P sc.n (w210353 ρ₀ g) E v ⊞₂ w922794 P ρ₀ A)))
      ((w.core P).v133105 (w334957 P sc.n (w210353 ρ₀ g) E v)) ≤ w648824.v670591 sc 3 := by
  have h7 : 7 ≤ (P : ℕ) := sc.ω.w899016 P w572634
  set t := w334957 (w := w) P sc.n (w210353 ρ₀ g) E v with ht
  set p := w922794 (w := w) P ρ₀ A with hp
  set ϱ : ℝ≥0 := (r : ℝ≥0) + ρ₀ with w633793
  have hA : w369767 A := w063112.w949131 w493827
  have hX : Loc X := w493827.1.comp Prod.fst
  have w611673 : Indep A X := (w369767.v255836 w493827).symm
  have ha : ∀ φ, w192414 sc.n (w210353 ρ₀ g φ) := fun φ i => (hst (φ, i)).smul _
  have w041845 : ∀ φ i, ∀ μ ∈ v383305 (P : ℕ), w210353 ρ₀ g φ i 0 μ ≤ ϱ := by
    intro φ i μ _
    show (((r - (i : ℕ) : ℕ) : ℝ≥0) + ρ₀) * g (φ, i) 0 μ ≤ ϱ
    have h1 : ((r - (i : ℕ) : ℕ) : ℝ≥0) ≤ (r : ℝ≥0) := by exact_mod_cast Nat.sub_le r i
    calc (((r - (i : ℕ) : ℕ) : ℝ≥0) + ρ₀) * g (φ, i) 0 μ ≤ ((r : ℝ≥0) + ρ₀) * 1 :=
          mul_le_mul (add_le_add h1 le_rfl) (hg _ _ _) (by positivity) (by positivity)
      _ = ϱ := mul_one _
  set η : ℝ := Fintype.card Φ * (4 * ϱ * (2 * sc.e)) with hη
  have w399197 : ∀ g' : w328301, w205776 g' X = X → dist (g' • t) t ≤ η := by
    intro g' hg'
    rw [ht, w864002 P sc.n h7 _ ha v hE g', dist_comm]
    refine (w487622 P sc.n h7 _ ha w041845 v hE (hE.w205776 g')).trans ?_
    have hs := w201666 w890153 P w572634 hnm X hX E hE w669738 g' hg'
    rw [hη]
    gcongr
  obtain ⟨q, hqX, hqt⟩ := w865409 X w399197
  obtain ⟨w237598, w840784⟩ := w667449 (w := w) P ρ₀ hA
  have w424751 : w831599 X (q ⊞₂ p) = q := by
    rw [w661912, w106827 w611673 (fun _ _ h => h) w237598 w840784 hqX, w565168.w606451 hqX]
  have hd : dist (w831599 X (t ⊞₂ p)) t ≤ 2 * η := by
    calc dist (w831599 X (t ⊞₂ p)) t ≤ dist (w831599 X (t ⊞₂ p)) (w831599 X (q ⊞₂ p)) + dist (w831599 X (q ⊞₂ p)) t :=
          dist_triangle _ _ _
      _ ≤ dist (t ⊞₂ p) (q ⊞₂ p) + dist q t := by
          exact add_le_add (w849039.w207485 (W := (w.core P).W') X (t ⊞₂ p) (q ⊞₂ p)) (le_of_eq (by rw [w424751]))
      _ ≤ (dist t q + dist p p) + dist q t := add_le_add (w933315 _ _ _ _) le_rfl
      _ ≤ 2 * η := by rw [dist_self, dist_comm]; linarith
  rw [(w.core P).w188693.dist_eq]
  refine hd.trans ?_
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have he := sc.w126749
  set u := sc.T ^ (1 / 1000 : ℝ) with w428303
  have hu0 : 0 ≤ u := Real.rpow_nonneg (by linarith) _
  have w391890 : u * u ≤ sc.T := by
    rw [w428303, ← Real.rpow_add (by linarith)]
    calc sc.T ^ (1 / 1000 + 1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hΦ : (Fintype.card Φ : ℝ) ≤ u := by
    refine le_trans ?_ hnm
    have : Fintype.card Φ ≤ Fintype.card (Φ × Fin (r + 1)) := by
      rw [Fintype.card_prod, Fintype.card_fin]
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos r)
    exact_mod_cast this
  have w680897 : (ϱ : ℝ) ≤ u := by rw [w633793]; push_cast; exact hρ
  have h1 := w920300.w648824.w261272.w852755 w890153
  have h13 : w648824.v670591 sc 1 ≤ w648824.v670591 sc 3 := by
    unfold w648824.v670591
    exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w728137 : (Fintype.card Φ : ℝ) * ϱ ≤ sc.T :=
    (mul_le_mul hΦ w680897 (by positivity) hu0).trans w391890
  have : 2 * η = 16 * ((Fintype.card Φ : ℝ) * ϱ) * sc.e := by rw [hη]; ring
  rw [this]
  have w306891 : 16 * ((Fintype.card Φ : ℝ) * ϱ) * sc.e ≤ 16 * (sc.T * sc.e) := by
    rw [mul_assoc]; gcongr
  have w706548 : 0 ≤ sc.T * sc.e := by positivity
  have w860464 : 1000 * (sc.T * sc.e) ≤ w648824.v670591 sc 1 := by rw [← mul_assoc]; exact h1
  linarith


end w920300.v173046.w020009
